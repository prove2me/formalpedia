-- Prove2me | solution 1 for GlobalTheory.SelMatrixCompare.isSelMatrix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:51:29.039318+00:00
-- url     : https://prove2.me/submissions/2efb5e8d-d0f9-44c7-92b8-5e5c4455d7a8

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Theorems.hex_d2.hex_64.Thm_GlobalTheory_SelMatrixCompare_mem_maxLam_iff
import Theorems.hex_4d.hex_cf.Thm_GlobalTheory_SelMatrixCompare_length_sel_of_computes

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
namespace GlobalTheory.SelMatrixCompare
theorem _root_.solution (i : X.Tw) (s : X.Sig i) (M : ℕ) {ι : Type} [Fintype ι]
    (d : ι → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) (Q : Finset (PlE D.host)) (a : ℕ)
    (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M ι)) :
    IsSelMatrix bkP i s M d Q a Φ ↔ Computes bkP i s M d Q Φ ∧ ∀ b c, ¬ IsUnit (Φ b c) :=
  ⟨fun h => ⟨h.1, fun b c => (mem_maxLam_iff X i M ι _).1 (h.2.2 b c)⟩, fun h =>
    have h2 : ∀ b c, Φ b c ∈ maxLam X i M ι := fun b c => (mem_maxLam_iff X i M ι _).2 (h.2 b c)
    ⟨h.1, length_sel_of_computes bkP i s M d Q a Φ h.1 h2, h2⟩⟩
end GlobalTheory.SelMatrixCompare
