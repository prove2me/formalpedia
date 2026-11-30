-- Prove2me | Theorems.hex_48.hex_98.Thm_P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_map_emb__e9de89f12277
-- name    : P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_map_emb__e9de89f12277
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:41.082481+00:00
-- url     : https://prove2.me/theorems/48986687-097c-5a8e-a2d5-7089c5089a9a
-- title:
--   P2 M Global Theory Companion Theory CTFin Cap Res map emb  e9de89f12277: P2 M Global Theory Companion Theory CTFin Cap Res map emb  e9de89f12277
-- statement:
--   The P2 M Global Theory Companion Theory CTFin Cap Res map emb  e9de89f12277 construction uses the P2 M Global Theory Companion Theory CTFin Cap Res map emb  e9de89f12277 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L12-L22

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliAuxiliaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapRes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_map_emb__e9de89f12277 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (e : Fin a ⊕ Fin b ≃ Fin n)
    (g : GL (Fin a) R × GL (Fin b) R) :
    GeneralLinearGroup.map f (GlobalTheory.SmGL.emb₂ R e g) =
      GlobalTheory.SmGL.emb₂ S e (GeneralLinearGroup.map f g.1, GeneralLinearGroup.map f g.2) := by sorry

alias «GlobalTheory».«CompanionTheory».«CTFin».«CapRes».«map_emb₂» := P2M_GlobalTheory_CompanionTheory_CTFin_CapRes_map_emb__e9de89f12277
