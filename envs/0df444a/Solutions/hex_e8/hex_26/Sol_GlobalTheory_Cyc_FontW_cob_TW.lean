-- Prove2me | solution 1 for GlobalTheory.Cyc.FontW.cob_TW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:19:28.889484+00:00
-- url     : https://prove2.me/submissions/6185eb37-836b-4e0f-a548-9ffd7195091f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_c8.hex_2f.Thm_GlobalTheory_Cyc_FontW_cob_two
import Theorems.hex_fc.hex_2c.Thm_GlobalTheory_Cyc_FontW_lattice_nhds
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_Cyc_FontW_free_OL
import Theorems.hex_e8.hex_2e.Thm_GlobalTheory_Cyc_FontW_finite_OL
import Theorems.hex_54.hex_f0.Thm_GlobalTheory_Cyc_FontW_OL_nhds
import Theorems.hex_cc.hex_5e.Thm_GlobalTheory_Cyc_FontW_perfect_Cb
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_Cyc_FontW_exists_trace
import Theorems.hex_9a.hex_75.Thm_GlobalTheory_Cyc_FontW_cpl_witt
import Theorems.hex_81.hex_92.Thm_GlobalTheory_Cyc_FontW_mem_Dv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000
namespace GlobalTheory.Cyc.FontW
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (K LL : FinExt l)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (H : Subgroup ↥(GK K))
    (hH : ((GK K).subtype.comp H.subtype).range = Hinf K) (c : ↥(latticeCocycles (resLat T H))) :
    ∃ b : TW (RW LL) T, ∀ (σ : ↥H) (t : ↥T.L.T), (t : T.V) = (c : ↥H → T.V) σ →
      (1 : RW LL) ⊗ₜ[↥(OL LL)] t =
        TWact (AI.gRW LL ((σ : ↥(GK K)) : GQ l)) T (σ : ↥(GK K)) b - b := by
  haveI := T.L.free
  haveI : Module.Finite ↥(OL LL) ↥T.L.T := Module.Finite.iff_fg.2 T.L.fg
  haveI := free_OL LL
  haveI := finite_OL LL
  haveI := perfect_Cb (l := l)
  obtain ⟨c, ⟨hcont, hcoc⟩, hT⟩ := c
  let c' : ↥H → ↥T.L.T := fun σ => ⟨c σ, hT σ (Set.mem_univ _)⟩
  have h1 : c 1 = 0 := by
    have := hcoc 1 1
    rw [mul_one, map_one, Module.End.one_apply] at this
    exact left_eq_add.1 this
  obtain ⟨b, hb⟩ := cob_two (O := ↥(OL LL)) (P := ↥T.L.T) (G := ↥H) l (𝓝 1) (cpl_witt l (Cb l))
    (fun σ => (AI.actWCbHom ((σ : ↥(GK K)) : GQ l)).toAlgHom) (fun σ => T.actT (σ : ↥(GK K)))
    (fun g h β => by
      change AI.actWCbHom ((g : ↥(GK K)) * (h : ↥(GK K))) β = _
      rw [map_mul]; rfl)
    (fun g h x => Subtype.ext (by
      change T.ρ ((g : ↥(GK K)) * (h : ↥(GK K))) x = _
      rw [map_mul]; rfl))
    (exists_trace AI K ((GK K).subtype.comp H.subtype)
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal) hH)
    c' (fun g h => Subtype.ext (hcoc g h)) (fun r => by
      have h2 := lattice_nhds T.L.T T.L.fg T.L.span (l ^ r)
        (OL_nhds LL _ (pow_ne_zero r (Fact.out : l.Prime).ne_zero))
      rw [← h1] at h2
      filter_upwards [hcont.continuousAt.preimage_mem_nhds h2] with g hg
      obtain ⟨t, ht, e⟩ := hg
      exact mem_Dv.2 ⟨⟨t, ht⟩, Subtype.ext e.symm⟩)
  refine ⟨b, fun σ t ht => ?_⟩
  obtain rfl : t = c' σ := Subtype.ext ht
  exact hb σ
end GlobalTheory.Cyc.FontW
