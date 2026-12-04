-- Prove2me | Theorems.hex_18.hex_50.Thm_Formalism_IndefR_CxPass_PassRep_cv_epM
-- name    : Formalism.IndefR.CxPass.PassRep.cv_epM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:33:48.220435+00:00
-- url     : https://prove2.me/theorems/18502014-4563-5ad4-9f6e-d7cf72991c01
-- title:
--   Pass Rep: cv ep M
-- statement:
--   The Pass Rep construction uses the cv ep M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L322-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L322-L326

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)

theorem Formalism.IndefR.CxPass.PassRep.cv_epM {s : ℕ} (H : I.Hyp s) (P : Subgroup G) (ψ : P →* Kˣ) (y : Fin I.Sg.D → K) :
    cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) ((I.epM P ψ).mulVec y) =
      ((I.A.fam.R I.A.fam.base.μ0).S.gaMat (I.A.fam.R I.A.fam.base.μ0).r (lvlIdem P ψ)).mulVec
        (cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) y) := by sorry
