-- Prove2me | Theorems.hex_28.hex_fc.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_ext_v
-- name    : CrystallineSemistableComparison.Onto.OmegaRestriction.ext_v
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:20.366155+00:00
-- url     : https://prove2.me/theorems/28fce9db-c332-5dc6-aa82-34ee909c037d
-- title:
--   Omega Restriction: ext v
-- statement:
--   The Omega Restriction construction uses the ext v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L62-L65

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.Onto.OmegaRestriction.ext_v {V V' : Z.Opens} (h : V' ≤ V) (k : inU q V' ≤ inU q V) (Λ' : Lifts q V')
    (T : (inU q V').FullSubcategory) (g : Sec q V) :
    (ext q h Λ').v ((ObjectProperty.ιOfLE k).obj T) g = Λ'.v T (rs h g) := by sorry
