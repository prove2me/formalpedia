-- Prove2me | Theorems.hex_1f.hex_10.Thm_Formalism_L2_DIV_FamIn3_side_well_formed
-- name    : Formalism.L2.DIV.FamIn3.side_well_formed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:04.147243+00:00
-- url     : https://prove2.me/theorems/1f10ceb7-834e-52ce-8f10-9b1b32e26b1f
-- title:
--   Fam In3: side well formed
-- statement:
--   The Fam In3 construction uses the side well formed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TrivialExtensionSideWellFormed.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TrivialExtensionSideWellFormed.lean#L20-L25

import Mathlib
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed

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

theorem Formalism.L2.DIV.FamIn3.side_well_formed {s : ℕ} (h : A3.fam3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub A3.fam3.amb3)
    (hst : Zs.Stable) (hin : Zs.InBlock) (hsep : A3.fam3.TypesSep3) : (A3.side3 P ψ Zs).WF := by sorry
