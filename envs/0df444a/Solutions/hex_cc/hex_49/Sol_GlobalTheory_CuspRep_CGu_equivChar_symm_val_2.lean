-- Prove2me | solution 2 for GlobalTheory.CuspRep.CGu.equivChar_symm_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.894974+00:00
-- url     : https://prove2.me/submissions/0525f209-0a09-47fe-b8f3-9527992bb2ed

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLEntireAndNonzeroAtOne
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep.CGu
variable (π : CGu E a)
theorem solution (χ : {χ : HChar E // χ.IsUnitary}) : ((equivChar E).symm χ).1 = CG.ofChar χ.1 := by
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
  | (try unfold equivChar; try unfold symm; try unfold CG.ofChar; first | rfl | simp_all | ring | omega | grind | aesop)
