-- Prove2me | Theorems.hex_34.hex_bb.Thm_GlobalTheory_SelMatrixCompare_compare
-- name    : GlobalTheory.SelMatrixCompare.compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:42:03.733462+00:00
-- url     : https://prove2.me/theorems/34bbd521-fb51-5a43-9712-0025c3f1d197
-- title:
--   Sel Matrix Compare: compare
-- statement:
--   The Sel Matrix Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerIffSelmerMatrixAtPrimes.lean#L167-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerIffSelmerMatrixAtPrimes.lean#L167-L173

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
open GlobalTheory GlobalTheory.SelMatrixCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)

theorem GlobalTheory.SelMatrixCompare.compare : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X),
    (ThmS bkP ↔ SelmerMatrixChosenPrimes bkP) ∧ (SelMatrix bkP → ThmS bkP) ∧
      ∀ (i : X.Tw) (s : X.Sig i) (M : ℕ) (ι : Type) [Fintype ι] (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M))))
        (Q : Finset (PlE D.host)) (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)),
        IsSelMatrix bkP i s M d Q a Φ ↔ Computes bkP i s M d Q Φ ∧ ∀ b c, ¬ IsUnit (Φ b c) := by sorry
