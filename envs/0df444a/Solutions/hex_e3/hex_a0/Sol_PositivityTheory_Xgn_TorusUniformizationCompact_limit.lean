-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:01:15.266872+00:00
-- url     : https://prove2.me/submissions/840fdfeb-6531-472f-a4b6-462208a58241

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_05.hex_47.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_ev_res
import Theorems.hex_21.hex_89.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_mem_basicOpen_iff
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_point_of_ringHom
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution {S : Scheme.{0}} {W : S.Opens} (hW : IsAffineOpen W) (F : Ultrafilter (Sp ℂ ⟶ S))
    (hF : ∀ᶠ z in (F : Filter (Sp ℂ ⟶ S)), centre z ∈ W) (hb : ∀ t, t ∈ bdd (F : Filter _) id W) :
    ∃ z, (F : Filter _) ≤ @nhds _ (anTop S) z := by
  classical
  let val : Γ(S, W) → (Sp ℂ ⟶ S) → ℂ := fun t z => if h : centre z ∈ W then ev W z h t else 0
  have hval : ∀ t z (h : centre z ∈ W), val t z = ev W z h t := fun t z h => dif_pos h
  have hconv : ∀ t, ∃ a, Tendsto (val t) F (𝓝 a) := by
    intro t
    obtain ⟨C, hC⟩ := hb t
    obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (F.map (val t)) (by
      rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
      filter_upwards [hC, hF] with z h1 h2
      rw [Set.mem_preimage, mem_closedBall_zero_iff, hval t z h2]
      exact h1 h2)
    exact ⟨a, ha⟩
  choose a ha using hconv
  let g : Γ(S, W) →+* ℂ :=
    { toFun := a
      map_one' := tendsto_nhds_unique (ha 1) (tendsto_const_nhds.congr' (by
        filter_upwards [hF] with z h
        rw [hval _ z h, map_one]))
      map_zero' := tendsto_nhds_unique (ha 0) (tendsto_const_nhds.congr' (by
        filter_upwards [hF] with z h
        rw [hval _ z h, map_zero]))
      map_mul' := fun s t => tendsto_nhds_unique (ha (s * t)) (((ha s).mul (ha t)).congr' (by
        filter_upwards [hF] with z h
        rw [hval _ z h, hval _ z h, hval _ z h, map_mul]))
      map_add' := fun s t => tendsto_nhds_unique (ha (s + t)) (((ha s).add (ha t)).congr' (by
        filter_upwards [hF] with z h
        rw [hval _ z h, hval _ z h, hval _ z h, map_add])) }
  obtain ⟨hc, hg⟩ := ArchC.point_of_ringHom hW g
  set z₀ : Sp ℂ ⟶ S := Spec.map (CommRingCat.ofHom g) ≫ hW.fromSpec with hz₀
  have hg' : ∀ t, ev W z₀ hc t = a t := hg
  refine ⟨z₀, ?_⟩
  refine (TopologicalSpace.tendsto_nhds_generateFrom_iff (m := id)).2 ?_
  rintro _ ⟨U, f, V, hV, rfl⟩ ⟨hU, hf⟩
  obtain ⟨d, hdU, hd⟩ := hW.exists_basicOpen_le (V := U) ⟨centre z₀, hU⟩ hc
  have hloc := hW.isLocalization_basicOpen d
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hbn⟩ := IsLocalization.surj (Submonoid.powers d)
    (S.presheaf.map (homOfLE hdU).op f : Γ(S, S.basicOpen d))
  have key : ∀ (z : Sp ℂ ⟶ S) (h : centre z ∈ W), ev W z h d ≠ 0 →
      ∃ hz : centre z ∈ U, evalAt U f z hz = ev W z h b / ev W z h d ^ n := by
    intro z h hne
    have hz := (mem_basicOpen_iff z h d).2 hne
    refine ⟨hdU hz, ?_⟩
    have e := congrArg (ev _ z hz) hbn
    have r : ∀ s : Γ(S, W), ev _ z hz (algebraMap Γ(S, W) Γ(S, S.basicOpen d) s) = ev W z h s :=
      fun s => ev_res (S.basicOpen_le d) z hz s
    rw [map_mul, r, r, ev_res, map_pow] at e
    rw [eq_div_iff (pow_ne_zero n hne)]
    exact e
  have hne : a d ≠ 0 := by
    rw [← hg']
    exact (mem_basicOpen_iff z₀ hc d).1 hd
  obtain ⟨_, e0⟩ := key z₀ hc (by rwa [hg'])
  rw [e0, hg', hg'] at hf
  have ht := ((ha b).div ((ha d).pow n) (pow_ne_zero n hne)).eventually (hV.mem_nhds hf)
  have ht2 := (ha d).eventually_ne hne
  filter_upwards [ht, ht2, hF] with z h1 h2 h
  rw [hval _ z h] at h2
  obtain ⟨hz, e⟩ := key z h h2
  refine ⟨hz, ?_⟩
  show evalAt U f z hz ∈ V
  rw [e, ← hval _ z h, ← hval _ z h]
  exact h1
end PositivityTheory.Xgn.TorusUniformizationCompact
