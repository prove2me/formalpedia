-- Prove2me | Theorems.hex_22.hex_07.Thm_P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4
-- name    : P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:11.224206+00:00
-- url     : https://prove2.me/theorems/220738fc-5406-5d8b-accd-538785d29dab
-- title:
--   P2 M Global Theory Tr Ell Base Chg map H diag H  9122a1f04be4: P2 M Global Theory Tr Ell Base Chg map H diag H  9122a1f04be4
-- statement:
--   The P2 M Global Theory Tr Ell Base Chg map H diag H  9122a1f04be4 construction uses the P2 M Global Theory Tr Ell Base Chg map H diag H  9122a1f04be4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChange.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChange.lean#L27-L31

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F : Type} [Field F] {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k']
  (ψ : k →ₐ[F] k')

theorem P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4 {A : Type} [Field A] [Algebra F A] (τ : A →ₐ[F] A) {m : ℕ} (G : Matrix (Fin m) (Fin m) A)
    (g : Formalism.UG.UJ (τ : A →+* A) G) : mapH τ G ψ (diagH τ G k g) = diagH τ G k' g := by sorry

alias «GlobalTheory».«TrEll».«BaseChg».«mapH_diagH'» := P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4
