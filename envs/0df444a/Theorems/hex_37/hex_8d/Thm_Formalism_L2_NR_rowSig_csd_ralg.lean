-- Prove2me | Theorems.hex_37.hex_8d.Thm_Formalism_L2_NR_rowSig_csd_ralg
-- name    : Formalism.L2.NR.rowSig_csd_ralg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:33:17.825116+00:00
-- url     : https://prove2.me/theorems/378db771-7532-4c07-bcb3-c66e3c3e1bc9
-- title:
--   NR: row Sig csd ralg
-- statement:
--   The NR construction uses the row Sig csd ralg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L156-L158

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open Formalism Formalism.L2 Formalism.L2.NR

theorem Formalism.L2.NR.rowSig_csd_ralg (D : D7) (hP : RowPar D) (a : D.nd.Loc) (σ : D.what₂.FT) (hσ : D.what₂.isot (D.nd.j a) σ ≠ ⊥)
    (hg : D.nd.goodRow σ) (π : D.naut.CG D.R.r) (hS : rowSig D a σ = [⟨D.R.r, π, 1⟩]) : D.naut.csd π ∧ D.naut.ralg π := by sorry
