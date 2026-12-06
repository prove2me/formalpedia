-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RelDual.trace_dual_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:41:58.201948+00:00
-- url     : https://prove2.me/submissions/c8e6879b-0c43-4a49-b8ab-38175e61c035

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_7d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealPadicGeneratorLogNormStatement
import Definitions.hex_c5.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCoordinate
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RelDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.RelDual
theorem _root_.solution (H : Host E) {f : ℕ} (B : Module.Basis (Fin f) (Kf H) E) (b : Fin f → 𝓞 E)
    (hB : ∀ k, B k = (b k : E)) (n : ℕ) (hspan : ∀ y : 𝓞 E, n • y ∈ Submodule.span (Ord H) (Set.range b))
    (k : Fin f) (a : 𝓞 E) :
    ∃ c ∈ Ord H, (c : E) = (Algebra.trace (Kf H) E ((n : E) * B.traceDual k * a) : Kf H) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Ord H)).1 (hspan a)
  let cK : Fin f → Kf H := fun i => ⟨(((c i : Ord H) : 𝓞 E) : E), mem_Kf_of_ord H (c i).2⟩
  have hx : (n : E) * a = ∑ i, cK i • B i := by
    have h1 := congrArg (algebraMap (𝓞 E) E) hc
    rw [map_sum, map_nsmul] at h1
    rw [nsmul_eq_mul] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, Algebra.smul_def, hB]
    rfl
  have h2 := B.traceDual.traceDual_repr_apply ((n : E) * a) k
  rw [Module.Basis.traceDual_traceDual, hx, Module.Basis.repr_sum_self, Algebra.traceForm_apply, ← hx] at h2
  refine ⟨c k, (c k).2, ?_⟩
  have h3 : (n : E) * B.traceDual k * a = (n : E) * a * B.traceDual k := by ring
  rw [h3, ← h2]
end GlobalTheory.CompanionTheory.Ar.RelDual
