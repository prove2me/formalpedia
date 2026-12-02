-- Prove2me | Theorems.hex_37.hex_2a.Thm_SheetDecomposition_sig_of_sgI
-- name    : SheetDecomposition.sig_of_sgI
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:23:15.143316+00:00
-- url     : https://prove2.me/theorems/372ab4c8-8227-5737-bc6a-7de62d62fb80
-- title:
--   Sheet Decomposition: sig of sg I
-- statement:
--   The Sheet Decomposition construction uses the sig of sg I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolArith.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolArith.lean#L13-L40

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_99.hex_de.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIndexEq
import Definitions.hex_32.hex_54.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [NumberField E] [IsCMField E]

theorem SheetDecomposition.sig_of_sgI {j j' : ℕ} (τ : E →+* ℂ) (G : Matrix (Fin (j + j')) (Fin (j + j')) E)
    (A : Matrix (Fin (j + j')) (Sg j j') ℂ) (h : Aᴴ * (G.map τ)ᵀ * A = sgI j j') :
    ∃ Q : Matrix (Fin (j + j')) (Fin (j + j')) ℂ, Q.det ≠ 0 ∧
      ReciprocityTheory.ChartRestriction.G.FD.gram τ G Q = Matrix.diagonal fun a : Fin (j + j') => ((sgn j (a : ℕ) : ℝ) : ℂ) := by sorry
