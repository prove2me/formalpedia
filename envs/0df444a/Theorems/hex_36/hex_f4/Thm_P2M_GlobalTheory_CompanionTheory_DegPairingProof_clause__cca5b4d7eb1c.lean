-- Prove2me | Theorems.hex_36.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__cca5b4d7eb1c
-- name    : P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__cca5b4d7eb1c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:47.882074+00:00
-- url     : https://prove2.me/theorems/36f472a1-cecf-5ffb-81ea-12dd16181089
-- title:
--   P2 M Global Theory Companion Theory Deg Pairing Proof clause  cca5b4d7eb1c: P2 M Global Theory Companion Theory Deg Pairing Proof clause  cca5b4d7eb1c
-- statement:
--   The P2 M Global Theory Companion Theory Deg Pairing Proof clause  cca5b4d7eb1c construction uses the P2 M Global Theory Companion Theory Deg Pairing Proof clause  cca5b4d7eb1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L564-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L564-L589

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__cca5b4d7eb1c (hWF : WedgeF) (hWI : WedgeI) (hMF : MulF) (hMI : MulI) (hPF : PairF) (hPI : PairI)
    (hSz : SzFin) (hFS : FinSupp) (hL : LogAbsBasic) (hC : ConjPlaces) (hB : DegBasisG) (hR : Radical)
    (x : GA E n) (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) (hW : img (nrm d) W = W) :
    deg x W ≤ deg x (W ⊓ perpD (conjE E) d W) +
      n * (cK E n + 1) * (1 + logSize (twConj (thetaA E n) x (ratGL E n d))) := by sorry

alias «GlobalTheory».«CompanionTheory».«DegPairingProof».«clause₁» := P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__cca5b4d7eb1c
