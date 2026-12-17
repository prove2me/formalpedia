-- Prove2me | Theorems.hex_1c.hex_24.Thm_GlobalTheory_detClose_norm_prod_sub_lt
-- name    : GlobalTheory.detClose_norm_prod_sub_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:28:48.086357+00:00
-- url     : https://prove2.me/theorems/1c241816-76ce-59d8-b6cd-afb647ab978c
-- title:
--   Global Theory: det Close norm prod sub lt
-- statement:
--   The Global Theory construction uses the det Close norm prod sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantPerturbationBound.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantPerturbationBound.lean#L11-L35

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantPerturbationBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.detClose_norm_prod_sub_lt {C : Type} [NormedField C] [IsUltrametricDist C] {ι : Type}
    (s : Finset ι) (f g : ι → C) (hf : ∀ i, ‖f i‖ ≤ 1) (hfg : ∀ i, ‖f i - g i‖ < 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < 1 := by sorry
