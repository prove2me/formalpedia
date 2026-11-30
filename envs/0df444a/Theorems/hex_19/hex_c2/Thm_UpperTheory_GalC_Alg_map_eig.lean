-- Prove2me | Theorems.hex_19.hex_c2.Thm_UpperTheory_GalC_Alg_map_eig
-- name    : UpperTheory.GalC.Alg.map_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:08:25.88602+00:00
-- url     : https://prove2.me/theorems/19c24c37-1b53-55b4-96fd-3dcfebdad85b
-- title:
--   Alg: map eig
-- statement:
--   The Alg construction uses the map eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L204-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L204-L211

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs

theorem UpperTheory.GalC.Alg.map_eig (x : S) : (heckeEig T act x.1).map (qK T act S) = heckeEig (cutT T S) (cutAct T act S) x := by sorry
