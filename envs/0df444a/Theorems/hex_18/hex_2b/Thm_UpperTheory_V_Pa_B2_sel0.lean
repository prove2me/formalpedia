-- Prove2me | Theorems.hex_18.hex_2b.Thm_UpperTheory_V_Pa_B2_sel0
-- name    : UpperTheory.V.Pa.B2.sel0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:12.417671+00:00
-- url     : https://prove2.me/theorems/182b54de-309b-5975-9e50-7760c61fd5e8
-- title:
--   B2: sel0
-- statement:
--   The B2 construction uses the sel0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/ImgCard.lean#L340-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/ImgCard.lean#L340-L364

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_63.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_CardSelmerMulCardBoundaryLeCardSelmerMatrix
import Definitions.hex_95.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_FiniteSelmerModuleOfFiniteCohomology
import Definitions.hex_78.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_FiniteTruncatedLocallyConstantMatrixSolutions
import Definitions.hex_94.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelLin
import Definitions.hex_ac.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelMap
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_4d.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ImgCard
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.V.Pa.B2.sel0 :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (d : ℕ) (dv : L.Vl → ℕ), l ≠ 2 → CohAx G0 d dv → ∃ C : ℕ, ∀ (e : ℕ) (D : Dat x.A (plOf G0)), IsOd (Glob.Hom.refl G0) x (x.Am e) D → Nat.card D.Sel ≤ Nat.card x.K ^ (k.g * e + C) := by sorry
