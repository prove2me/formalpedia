-- Prove2me | solution 1 for GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm.intV_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:13:50.517098+00:00
-- url     : https://prove2.me/submissions/71fa8e67-eaf5-4c33-92a1-15383d1865f6

import Theorems.hex_b6.hex_9f.Thm_GlobalTheory_QNormal_intAt_sum
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalForm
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → Fin N → E)
    (h : ∀ i ∈ s, IntV P (f i)) : IntV P (∑ i ∈ s, f i) := by
  intro l
  simpa only [Finset.sum_apply] using
    (GlobalTheory.QNormal.intAt_sum (P := P) s (fun i => f i l) (fun i hi => h i hi l))
