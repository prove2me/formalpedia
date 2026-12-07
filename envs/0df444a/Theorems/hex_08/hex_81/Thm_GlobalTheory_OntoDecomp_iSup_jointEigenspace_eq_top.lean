-- Prove2me | Theorems.hex_08.hex_81.Thm_GlobalTheory_OntoDecomp_iSup_jointEigenspace_eq_top
-- name    : GlobalTheory.OntoDecomp.iSup_jointEigenspace_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:52:40.944427+00:00
-- url     : https://prove2.me/theorems/08817236-34a7-5f97-a31e-a231893b0310
-- title:
--   Onto Decomp: i Sup joint Eigenspace eq top
-- statement:
--   The Onto Decomp construction uses the i Sup joint Eigenspace eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicitySpaceSpanFullSphericalHeckeEigenpart.lean#L22-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicitySpaceSpanFullSphericalHeckeEigenpart.lean#L22-L67

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_2b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStageLevelSphericalOffSetStatement
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_67.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicitySpaceSpanFullSphericalHeckeEigenpart
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OntoDecomp

theorem GlobalTheory.OntoDecomp.iSup_jointEigenspace_eq_top {E I : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ip : E → E → ℂ) (hlin : ∀ x y z (c : ℂ), ip x (y + c • z) = ip x y + c * ip x z)
    (hherm : ∀ x y, ip y x = star (ip x y)) (hpos : ∀ x, x ≠ 0 → 0 < (ip x x).re)
    (op : I → Module.End ℂ E) (hc : ∀ i j, Commute (op i) (op j))
    (hadj : ∀ i, ∃ i', ∀ x y, ip (op i x) y = ip x (op i' y)) :
    (⨆ x : I → ℂ, ⨅ i, (op i).eigenspace (x i)) = ⊤ := by sorry
