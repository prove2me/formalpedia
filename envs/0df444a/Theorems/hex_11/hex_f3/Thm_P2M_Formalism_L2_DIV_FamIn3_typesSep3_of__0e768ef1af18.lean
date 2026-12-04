-- Prove2me | Theorems.hex_11.hex_f3.Thm_P2M_Formalism_L2_DIV_FamIn3_typesSep3_of__0e768ef1af18
-- name    : P2M_Formalism_L2_DIV_FamIn3_typesSep3_of__0e768ef1af18
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:59:43.123285+00:00
-- url     : https://prove2.me/theorems/11f31aee-e37b-52b0-b121-8e082f978c94
-- title:
--   P2 M Formalism L2 DIV Fam In3 types Sep3 of  0e768ef1af18: P2 M Formalism L2 DIV Fam In3 types Sep3 of  0e768ef1af18
-- statement:
--   The P2 M Formalism L2 DIV Fam In3 types Sep3 of  0e768ef1af18 construction uses the P2 M Formalism L2 DIV Fam In3 types Sep3 of  0e768ef1af18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TrivialExtensionSideWellFormed.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TrivialExtensionSideWellFormed.lean#L27-L29

import Mathlib
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.FamIn3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T : Type} {m : ℕ} (A3 : FamIn3 K G Pl0 I0 Ty T m)

theorem P2M_Formalism_L2_DIV_FamIn3_typesSep3_of__0e768ef1af18 (hq : ∀ P, A3.A.q P ≠ 0) (h0 : ∀ P, A3.A.heckeR A3.A.μ0 (P, 0) = 1)
    (hc : Col.PairComm (A3.A.heckeR A3.A.μ0)) (hI : A3.fam3.TrISep) : A3.fam3.TypesSep3 := by sorry

alias «Formalism».«L2».«DIV».«FamIn3».«typesSep3_of'» := P2M_Formalism_L2_DIV_FamIn3_typesSep3_of__0e768ef1af18
