-- Prove2me | Theorems.hex_2c.hex_38.Thm_UpperTheory_pair_data_local_frames
-- name    : UpperTheory.pair_data_local_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:55.918137+00:00
-- url     : https://prove2.me/theorems/2c3881aa-ccf9-50b1-b0bc-82dcbd76a622
-- title:
--   Upper Theory: pair data local frames
-- statement:
--   The Upper Theory construction uses the pair data local frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PairDataLocalFrames.lean#L292-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PairDataLocalFrames.lean#L292-L393

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRegularFunctionAtPoint
import Definitions.hex_4b.hex_1a.Def_Development_AutomorphicArithmetic_DivisorFrames_SideDataNonunitOnChart
import Definitions.hex_e3.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_SideDataGoodOnOpen
import Definitions.hex_4a.hex_b2.Def_Development_AutomorphicArithmetic_DivisorFrames_JoinedMatrixDetValuationOne
import Definitions.hex_70.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_JoinedMatricesValuationCompare
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializingStatement
import Definitions.hex_bb.hex_66.Def_Development_AutomorphicArithmetic_DivisorFrames_PairDataLocalFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
open UpperTheory.AdelicLocalFrames

theorem UpperTheory.pair_data_local_frames :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (C : CxSt F) (N : ℕ) (A : Fin N → Adl C Y) (p : ℕ), p.Prime → PairData A p → LocFrames A p := by sorry
