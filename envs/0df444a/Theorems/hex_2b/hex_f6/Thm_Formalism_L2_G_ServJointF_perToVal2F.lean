-- Prove2me | Theorems.hex_2b.hex_f6.Thm_Formalism_L2_G_ServJointF_perToVal2F
-- name    : Formalism.L2.G.ServJointF.perToVal2F
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:49:43.124157+00:00
-- url     : https://prove2.me/theorems/2bf69f2c-74b6-5145-9c42-f04b3633705e
-- title:
--   Serv Joint F: per To Val2 F
-- statement:
--   The Serv Joint F construction uses the per To Val2 F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L42-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L42-L82

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJointF
open Formalism.L2.G.ServJoint

theorem Formalism.L2.G.ServJointF.perToVal2F (D : D7) (B : ColBrF D) (hB : B.Tied) (u : D.what₂.Word) (t : B.Bs.Tup) (hcut : CutUp D (B.tup t))
    (z : HeightOneSpectrum (𝓞 D.what₂.LL)) (s : ℝ) (N : Set (Fin (B.Dc.a (B.wU u)) → D.what₂.LL))
    (h : ∀ x ∈ N, ∀ F ∈ (D.what₂.Mtilde (B.tup t)).carrier, F ∈ D.what₂.V0 (B.tup t) →
      ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u (B.tup t) (D.jN u (B.eNu u x)) F ∧
        (y = 0 ∨ s ≤ (vAdd z y : ℝ))) :
    LocalValuationBoundAt B.Dc (B.wU u) t (Submodule.span (𝓞 D.what₂.LL) N) z s := by sorry
