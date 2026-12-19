-- Prove2me | Theorems.hex_08.hex_db.Thm_CVQKD_VirtualSymmetry_discard_undoClassicalFlag_physicalFlagged
-- name    : CVQKD.VirtualSymmetry.discard_undoClassicalFlag_physicalFlagged
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:22.812828+00:00
-- url     : https://prove2.me/theorems/08dbe753-82cf-5843-a05e-85710174490c
-- title:
--   discard undo Classical Flag physical Flagged (VirtualSymmetry.MeasuredFlag)
-- statement:
--   In the `CVQKD.VirtualSymmetry.MeasuredFlag` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.discard_undoClassicalFlag_physicalFlagged`) establishes the following result: Discarding the independent flag returns precisely the original accepted ordinary heterodyne field, retaining both X and Y and the entire Eve state.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 18 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.discard_undoClassicalFlag_physicalFlagged` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.discard_undoClassicalFlag_physicalFlagged (n K : ℕ) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (A : Set (Outcome n × Outcome n)) (hA : ∀ (j : Flag n K) z, z ∈ A ↔ (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A) (z : Outcome n × Outcome n) : discardFlag (undoClassicalFlag n (fixedEnsemble n K).un...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/MeasuredFlag.lean#L138-L152

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual physical flagged attack has exactly the rotated-record
classical density field. All Eve operators and both honest records survive. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem CVQKD.VirtualSymmetry.discard_undoClassicalFlag_physicalFlagged (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    discardFlag (undoClassicalFlag n (fixedEnsemble n K).unitary
      (acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))) z) =
      acceptedDensity n A (ofPositive ρ hρ) z := by sorry
