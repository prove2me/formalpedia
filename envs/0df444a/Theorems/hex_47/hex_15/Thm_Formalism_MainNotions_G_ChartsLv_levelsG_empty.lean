-- Prove2me | Theorems.hex_47.hex_15.Thm_Formalism_MainNotions_G_ChartsLv_levelsG_empty
-- name    : Formalism.MainNotions.G.ChartsLv.levelsG_empty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:27.925153+00:00
-- url     : https://prove2.me/theorems/47150968-5ece-51ec-8f1f-7140b4c24bf9
-- title:
--   Charts Lv: levels G empty
-- statement:
--   The Charts Lv construction uses the levels G empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BaseLevels/LevelsGEmpty.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BaseLevels/LevelsGEmpty.lean#L81-L84

import Definitions.hex_c4.hex_b7.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelsOfChChartsCover
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
  {L : ColLevel R F E sp gp C A clsLat} {p : ℕ} {G : GAtP p}
variable (X : Formalism.L2.Herm.GLevTie L G) (Fl : Fills G) (M : ℕ) (Nj : ℕ → ℕ)
    (hN : ∀ i, i < M → G.P.m + (i + 1) * (Fl.t + 1) + 1 = Nj i) (Ch : ∀ i, i < M → Type) [∀ i h, Finite (Ch i h)]
    (St : ∀ i (h : i < M), Ch i h → ChartG X (Nj i))

theorem Formalism.MainNotions.G.ChartsLv.levelsG_empty (j : ℕ) (hj : M < j) : IsEmpty ((levelsG X Fl M Nj hN Ch St).comp j) := by sorry
