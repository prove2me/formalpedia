-- Prove2me | Theorems.hex_1a.hex_3d.Thm_GlobalTheory_IntTerm_Conv_lattice_unimodular
-- name    : GlobalTheory.IntTerm.Conv.lattice_unimodular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:50:33.990463+00:00
-- url     : https://prove2.me/theorems/1a3dedaa-844e-5dcc-9d33-a33a92d3d47f
-- title:
--   Conv: lattice unimodular
-- statement:
--   The Conv construction uses the lattice unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L83-L91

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
  {Λ : Submodule (𝓞 E) (Fin S.rank → E)} {F : LFlag S r T}

theorem GlobalTheory.IntTerm.Conv.lattice_unimodular (h : SelfDual (starRingEnd E) S.gram Λ) :
    Submodule.IsLattice E (latV S Λ) ∧ Formalism.HermitianLatticesTheory.IsUnimodular S.hT (latV S Λ) := by sorry
