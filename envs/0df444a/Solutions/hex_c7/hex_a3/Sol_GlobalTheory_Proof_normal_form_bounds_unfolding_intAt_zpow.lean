-- Prove2me | solution 1 for GlobalTheory.Proof.normal_form_bounds_unfolding.intAt_zpow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:13:42.786692+00:00
-- url     : https://prove2.me/submissions/b1534398-487c-4b37-8a95-3719588196d9

import Theorems.hex_79.hex_b5.Thm_Formalism_L2_Col_ChainCounts_intAt_zpow_mul
import Theorems.hex_80.hex_2b.Thm_Formalism_L2_Col_ChainCounts_intAt_one
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_3c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.normal_form_bounds_unfolding
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance GlobalTheory.Proof.NormalFormAtPrime
variable {E : Type} [Field E] [NumberField E]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {k : ℤ} (hk : 0 ≤ k) : IntAt P ((qOf P : E) ^ k) := by
  simpa using (Formalism.L2.Col.ChainCounts.intAt_zpow_mul (P := P) (k := k) hk (a := (1 : E)) (Formalism.L2.Col.ChainCounts.intAt_one P))
