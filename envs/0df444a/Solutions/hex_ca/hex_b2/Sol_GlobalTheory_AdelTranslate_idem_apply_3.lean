-- Prove2me | solution 3 for GlobalTheory.AdelTranslate.idem_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:12.2063+00:00
-- url     : https://prove2.me/submissions/c24f1f63-5ff6-4083-87ec-3f3b96824b69

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelTranslate
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
open Classical
theorem solution (k : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    idem F k v = if (k : 𝓞 F) ∈ v.asIdeal then 1 else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold v.asIdeal; first | rfl | simp_all | ring | omega | grind | aesop)
