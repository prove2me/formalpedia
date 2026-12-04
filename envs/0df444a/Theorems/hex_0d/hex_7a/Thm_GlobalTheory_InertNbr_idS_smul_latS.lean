-- Prove2me | Theorems.hex_0d.hex_7a.Thm_GlobalTheory_InertNbr_idS_smul_latS
-- name    : GlobalTheory.InertNbr.idS_smul_latS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:11.953754+00:00
-- url     : https://prove2.me/theorems/0d7a0ef9-a0f4-5ea1-9c2a-aedab7c0cf34
-- title:
--   Inert Nbr: id S smul lat S
-- statement:
--   The Inert Nbr construction uses the id S smul lat S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvMulIntAway.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvMulIntAway.lean#L13-L43

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_ed.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMulIntAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.InertNbr.idS_smul_latS (I : Ideal (𝓞 E)) (N : Submodule (𝓞 E) (Fin n → E)) {t : Formalism.L2.Herm.intAf F E}
    (ht : t ∈ idS F I) {u : Fin n → E ⊗[F] Formalism.L2.Herm.Af F}
    (hu : u ∈ Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) N) :
    t • u ∈ Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (I • N) := by sorry
