-- Prove2me | Theorems.hex_11.hex_e5.Thm_GlobalTheory_KFormsCmp_act_iff
-- name    : GlobalTheory.KFormsCmp.act_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:58:41.455525+00:00
-- url     : https://prove2.me/theorems/11e52242-a157-58c3-bc11-fafdc3acf02b
-- title:
--   KForms Cmp: act iff
-- statement:
--   The KForms Cmp construction uses the act iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StabCardOfStabTie.lean#L525-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StabCardOfStabTie.lean#L525-L576

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
variable {T}

theorem GlobalTheory.KFormsCmp.act_iff {i : ℕ} {a a' : APt T i} {p p' : T.Lab i} (h : Over T i a p) (h' : Over T i a' p')
    (γ : UF T.X.E (D.R.N i)) (g : GLG T.X.E (D.R.N i) T.Pr.vGs)
    (c : GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K))) (κ : T.SB → T.AutX i)
    (hκ : ∀ P, p'.2.1.fr P = γ.1 * p.2.1.fr P * κ P) :
    a'.1 = ((γ, g, c) : UF T.X.E (D.R.N i) × GLG T.X.E (D.R.N i) T.Pr.vGs ×
        GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K))) • a.1 ↔
      p'.2.1.deco = (γ, (1 : GLG T.X.E (D.R.N i) ∅)) • p.2.1.deco ∧
      (∀ w : T.Pr.vGs, ∀ x ∈ stdAt T.X.E (D.R.N i) w.1, redV w.1 x = (g w).1.mulVec (redV w.1 (κ (inG T w) x))) ∧
      ∀ P, κ (inQ T P) = ((c P)⁻¹).1 := by sorry
