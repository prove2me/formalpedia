-- Prove2me | Theorems.hex_42.hex_8d.Thm_Formalism_L2_G_Model_repr_prod
-- name    : Formalism.L2.G.Model.repr_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:18:09.940056+00:00
-- url     : https://prove2.me/theorems/428de6c1-1c14-4d75-973b-8d3f9b27cf8e
-- title:
--   Model: repr prod
-- statement:
--   The Model construction uses the repr prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean#L38-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean#L38-L65

import Definitions.hex_85.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideDef
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}

theorem Formalism.L2.G.Model.repr_prod (V : S → Submodule Kf (MvPolynomial (Fin k × Fin n) Kf)) {I : S → Type} [∀ s, Fintype (I s)]
    (b : ∀ s, Module.Basis (I s) Kf (V s)) (x : Module.Basis (∀ s, I s) Kf (tensorLat Kf Kf V))
    (hx : ∀ i, ((x i : tensorLat Kf Kf V) : MvPolynomial (S × (Fin k × Fin n)) Kf) =
        ∏ s, blockEmb Kf s ((b s (i s) : V s) : MvPolynomial (Fin k × Fin n) Kf))
    (F : ∀ s, V s) (T : tensorLat Kf Kf V)
    (hT : (T : MvPolynomial (S × (Fin k × Fin n)) Kf) =
      ∏ s, blockEmb Kf s ((F s : V s) : MvPolynomial (Fin k × Fin n) Kf)) (i : ∀ s, I s) :
    x.repr T i = ∏ s, (b s).repr (F s) (i s) := by sorry
