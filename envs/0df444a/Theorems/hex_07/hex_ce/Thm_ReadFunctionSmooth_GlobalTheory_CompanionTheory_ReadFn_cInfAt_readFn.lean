-- Prove2me | Theorems.hex_07.hex_ce.Thm_ReadFunctionSmooth_GlobalTheory_CompanionTheory_ReadFn_cInfAt_readFn
-- name    : ReadFunctionSmooth.GlobalTheory.CompanionTheory.ReadFn.cInfAt_readFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:48.167346+00:00
-- url     : https://prove2.me/theorems/07ceaa23-2d72-57c7-8045-fb19dc3bc746
-- title:
--   Read Fn: c Inf At read Fn
-- statement:
--   The Read Fn construction uses the c Inf At read Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadFnCInfAtOfSmooth.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadFnCInfAtOfSmooth.lean#L13-L30

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReadFunctionSmooth
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
open ReadFunctionSmooth.GlobalTheory ReadFunctionSmooth.GlobalTheory.CompanionTheory ReadFunctionSmooth.GlobalTheory.CompanionTheory.ReadFn

theorem ReadFunctionSmooth.GlobalTheory.CompanionTheory.ReadFn.cInfAt_readFn : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e)
    (I : ManIs M Y) (f : M.Fun), M.Smooth f → ∀ σ y, CInfAt (readFn I f σ) y := by sorry
