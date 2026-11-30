-- Prove2me | solution 1 for GlobalTheory.DegAsm.TermPair.mem_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:21.814787+00:00
-- url     : https://prove2.me/submissions/5123cd21-e40b-4769-9499-559f6be00f27

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_83.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpaceStatement
import Definitions.hex_91.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDefiniteSpaceIsometryOfAdaptedPairStatement
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TripOfTerms
import Theorems.hex_2e.hex_85.Thm_GlobalTheory_DegAsm_TermPair_mem_X_iff
import Theorems.hex_f2.hex_17.Thm_GlobalTheory_DegAsm_TermPair_mem_smul_iff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_96.hex_0b.Thm_Formalism_HermitianLatticeCounting_P_jointSpan_comm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ModIdent_gsmul_mem
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_ModIdent_jointSpan_comm
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_ModIdent_mem_iota
import Theorems.hex_16.hex_4b.Thm_GlobalTheory_ModIdent_mem_perp_lattice_flag_iff
import Theorems.hex_c3.hex_e8.Thm_GlobalTheory_ModIdent_orth_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.TermPair
open GlobalTheory.ModIdent GlobalTheory.DegAsm.AdaptInv
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  {H : HermSpace K V} {r : ℕ}
omit [NumberField K]
namespace GlobalTheory.DegAsm.TermPair
theorem _root_.solution {F G : FlagD H r} {HW : HermSpace K W} {e : W →ₗ[K] V} (he : IsEmb F HW e)
    (hI : ∀ v ∈ F.X, (∀ w ∈ V0 F G, H.B v w = 0) → v ∈ G.X)
    (hlift : ∀ w : V, (∀ a : Fin (r + 1), H.B (F.e a) w = 0) → ∃ x ∈ F.X, ∀ v ∈ V0 F G, H.B v (w - x) = 0)
    {γ : V ≃ₗ[K] V} {h : W ≃ₗ[K] W} (hγ : ∀ a, G.e a = γ (F.e a)) (hh : IsH F G e γ h) (g : ℕ)
    (Λ' : Submodule (𝓞 K) V) (w v : W) :
    (h w, v) ∈ (datOf F G e g (γ • Λ')).2 ↔
      ∃ x ∈ Λ', ∃ m ∈ γ • Λ', e w - x ∈ F.X ∧ e v - (γ x + (g : K) • m) ∈ F.X := by
  obtain ⟨y, hy, hy1, hy2⟩ := hh w
  have hy' : ∀ u ∈ V0 F G, H.B y u = 0 := (mem_perp_iff H _ _).1 hy
  constructor
  · intro hm
    have hm' : (e (h w), e v) ∈ iotaGraph F G (γ • Λ') (g : 𝓞 K) ⊔ (rs (𝓞 K) F.X).prod (rs (𝓞 K) F.X) := hm
    obtain ⟨⟨a, b⟩, hab, ⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := Submodule.mem_sup.1 hm'
    obtain ⟨e1, e2⟩ := Prod.mk.inj hst
    have hs : s ∈ F.X := hs
    have ht : t ∈ F.X := ht
    obtain ⟨ha, -, l, hl, m, hm, h1, h2⟩ := (mem_iota F G _ g a b).1 hab
    have ha' := ((mem_perp_lattice_flag_iff G F _ a).1 ha).1
    rw [jointSpan_comm] at ha'
    have k1 : y - a ∈ G.X := by
      refine hI _ ?_ fun u hu => by simp [hy' u hu, ha' u hu]
      have := F.X.add_mem hy1 hs
      rw [← e1] at this
      convert this using 1; abel
    refine ⟨γ.symm l, by rw [← mem_smul_iff γ]; simpa using hl, m, hm, ?_, ?_⟩
    · rw [← mem_X_iff hγ, map_sub, LinearEquiv.apply_symm_apply]
      have := G.X.sub_mem (G.X.add_mem k1 h1) hy2
      convert this using 1; abel
    · rw [LinearEquiv.apply_symm_apply, ← e2]
      have := F.X.add_mem h2 ht
      convert this using 1; abel
  · rintro ⟨x, hx, m, hm, h1, h2⟩
    have hx' := (mem_smul_iff γ Λ' x).2 hx
    obtain ⟨s, hs, hb⟩ := hlift (e v) ((he.2 _).2 (Submodule.mem_sup_left ⟨v, rfl⟩))
    have k1 : y - γ x ∈ G.X := by
      have := G.X.add_mem hy2 ((mem_X_iff hγ _).2 h1)
      rw [map_sub] at this
      convert this using 1; abel
    have k2 : e v - s - (γ x + (g : K) • m) ∈ F.X := by
      have := F.X.sub_mem h2 hs
      convert this using 1; abel
    show (e (h w), e v) ∈ iotaGraph F G (γ • Λ') (g : 𝓞 K) ⊔ (rs (𝓞 K) F.X).prod (rs (𝓞 K) F.X)
    refine Submodule.mem_sup.2 ⟨(y, e v - s), (mem_iota F G _ g _ _).2 ⟨?_, ?_, γ x, hx', m, hm, k1, k2⟩,
      (-(y - e (h w)), s), ⟨F.X.neg_mem hy1, hs⟩, by simp⟩
    · exact (mem_perp_lattice_flag_iff G F _ _).2 ⟨by rw [jointSpan_comm]; exact hy', _, hx', k1⟩
    · exact (mem_perp_lattice_flag_iff F G _ _).2 ⟨fun u hu => orth_symm (hb u hu), _,
        Submodule.add_mem _ hx' (gsmul_mem g hm), k2⟩
end GlobalTheory.DegAsm.TermPair
