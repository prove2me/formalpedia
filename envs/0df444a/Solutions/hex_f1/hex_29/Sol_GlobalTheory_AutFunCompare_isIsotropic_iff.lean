-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.isIsotropic_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:13:46.197379+00:00
-- url     : https://prove2.me/submissions/68c2dbf3-5ab9-4e6d-964b-2778b8fe23b3

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Theorems.hex_f9.hex_18.Thm_GlobalTheory_AutFunCompare_exists_colSpan
import Theorems.hex_f6.hex_4c.Thm_GlobalTheory_AutFunCompare_isIsoFrame_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
variable {D : D7} (V : HSp D)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution (W : Submodule D.host.E V.V) : IsIsotropic V W ↔
    ∃ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), IsIsoFrame V C ∧ colSpan V C = W := by
  constructor
  · intro h
    obtain ⟨r, C, hC, rfl⟩ := exists_colSpan V W
    exact ⟨r, C, (isIsoFrame_iff V C).2 ⟨hC, h⟩, rfl⟩
  · rintro ⟨r, C, hC, rfl⟩
    exact ((isIsoFrame_iff V C).1 hC).2
end GlobalTheory.AutFunCompare
