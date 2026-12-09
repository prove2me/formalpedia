-- Prove2me | Theorems.hex_2a.hex_04.Thm_PositivityTheory_Rg_Sw_Glob_DerOneCH_finPart_mul
-- name    : PositivityTheory.Rg.Sw.Glob.DerOneCH.finPart_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:43:32.534116+00:00
-- url     : https://prove2.me/theorems/2a0423f4-b740-5d96-b8c4-6860d69fc3e2
-- title:
--   Der One CH: fin Part mul
-- statement:
--   The Der One CH construction uses the fin Part mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerOneC.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerOneC.lean#L54-L56

import Definitions.hex_2c.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneSt
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_80.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunction
import Definitions.hex_f5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsAtTauChart
import Definitions.hex_dc.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneC
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DerOneCH
open PositivityTheory.Rg.Sw.Glob.DerOneH
variable {D : D7} {n : ℕ} {V : HSp D} {θ : InfFam D} {τ : D.what₂.Tau}

theorem PositivityTheory.Rg.Sw.Glob.DerOneCH.finPart_mul {r : ℕ} (A : Matrix (Fin r) (Fin r) (AE D)) (z : Mx D r n) :
    (HMul.hMul A z).map (finPart D) = HMul.hMul (A.map (finPart D)) (z.map (finPart D)) := by sorry
