-- Prove2me | Theorems.hex_3a.hex_c5.Thm_GlobalTheory_T_readFn_cInfAt_of_smooth
-- name    : GlobalTheory.T.readFn_cInfAt_of_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:31:00.357038+00:00
-- url     : https://prove2.me/theorems/3ac5281b-e86c-5f29-9435-040f3b4ef963
-- title:
--   T: read Fn c Inf At of smooth
-- statement:
--   The T construction uses the read Fn c Inf At of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadFnCInfAtOfSmoothStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadFnCInfAtOfSmoothStatement.lean#L7-L8

import Mathlib
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmooth
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_02.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmoothStatement
import Theorems.hex_25.hex_b7.Thm_GlobalTheory_Adopt_readFn_cInfAt_of_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.readFn_cInfAt_of_smooth : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (f : M.Fun), M.Smooth f → ∀ σ y, CInfAt (readFn I f σ) y := by sorry
