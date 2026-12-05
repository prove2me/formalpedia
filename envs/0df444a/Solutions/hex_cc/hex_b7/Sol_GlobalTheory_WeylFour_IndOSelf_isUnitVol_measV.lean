-- Prove2me | solution 1 for GlobalTheory.WeylFour.IndOSelf.isUnitVol_measV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:45.398581+00:00
-- url     : https://prove2.me/submissions/8f400d24-cf15-4f92-9bb6-f966f61f6a81

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_28.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSelfDualOfHasConductor
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_70.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIndicatorFourier
import Theorems.hex_6d.hex_d1.Thm_GlobalTheory_SplitWeil_isUnitVol_iff_isSelfDual
import Theorems.hex_63.hex_df.Thm_GlobalTheory_WeylFour_IndOSelf_exists_selfDual
import Theorems.hex_c8.hex_e5.Thm_GlobalTheory_WeylFour_IndOSelf_hasConductor_psiC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.WeylFour GlobalTheory.WeylFour.IndOSelf
open ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] GlobalTheory.WeylFour.IndOSelf.borelFvAt
theorem solution (ψ : AddChar (AF F) ℂ) (v : Pl F) (hψ : PsiUnr ψ v) :
    GlobalTheory.SplitWeil.IsUnitVol (measV ψ v) := by
  have hex := exists_selfDual ψ v hψ
  have hm : measV ψ v = hex.choose := by simp only [measV, dif_pos hex]
  have hs := hex.choose_spec
  rw [hm]
  exact (GlobalTheory.SplitWeil.isUnitVol_iff_isSelfDual (hasConductor_psiC ψ v hψ) _).2 ⟨hs.1, fun f hf => hs.2 f hf⟩
