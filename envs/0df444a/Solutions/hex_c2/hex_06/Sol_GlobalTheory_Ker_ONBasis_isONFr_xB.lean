-- Prove2me | solution 1 for GlobalTheory.Ker.ONBasis.isONFr_xB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:19:08.249151+00:00
-- url     : https://prove2.me/submissions/5e6e9c26-a8db-4c13-97e7-335dfb8a0fcf

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Theorems.hex_13.hex_c9.Thm_GlobalTheory_Ker_ONBasis_mat_xB
import Theorems.hex_76.hex_4d.Thm_GlobalTheory_Ker_ONBasis_gram_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate ComplexOrder Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ONBasis
variable {D : D7} {S T : HSp D} (C : Ctx S T)
namespace GlobalTheory.Ker.ONBasis
theorem _root_.solution {B : C.Bas} (hB : C.IsB B) : IsONFr C.X (C.xB B) := by
  intro σ
  obtain ⟨τ, rfl⟩ := C.m.e.surjective σ
  rw [mat_xB C B τ, gram_conj C τ]
  exact hB τ
end GlobalTheory.Ker.ONBasis
