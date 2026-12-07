-- Prove2me | Theorems.hex_48.hex_65.Thm_GlobalTheory_IntTerm_Conv_conventions
-- name    : GlobalTheory.IntTerm.Conv.conventions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:17.834852+00:00
-- url     : https://prove2.me/theorems/48659a7a-fdf5-5e04-a14f-62ec66fdc1e7
-- title:
--   Conv: conventions
-- statement:
--   The Conv construction uses the conventions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L198-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L198-L205

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Definitions.hex_6e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubMemDifferentIdeal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions IsDedekindDomain
open Formalism.MainNotions.S (FlagG XS ddS FrameOK)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS XLam IsFixedConv FixedHyp)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm GlobalTheory.IntTerm.Conv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem GlobalTheory.IntTerm.Conv.conventions : ∀ (D : D7) (u u' : D.what₂.Word) (t : RecTerm D u u'),
    Formalism.MainNotions.S.Lat.FixedHyp D t.abelian₂ t.fl ∧ Formalism.MainNotions.S.Lat.IsFixedConv t.abelian₂ (Formalism.MainNotions.S.Lat.gS D) t.fl' ∧
      Formalism.MainNotions.S.FrameOK D t.abelian₂ t.fl' ∧ Formalism.MainNotions.S.Lat.XLam t.abelian₂ t.fl = Formalism.MainNotions.S.XS D t.fl.fl := by sorry
