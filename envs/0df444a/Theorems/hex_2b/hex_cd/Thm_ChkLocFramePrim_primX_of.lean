-- Prove2me | Theorems.hex_2b.hex_cd.Thm_ChkLocFramePrim_primX_of
-- name    : ChkLocFramePrim.primX_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:12:13.227647+00:00
-- url     : https://prove2.me/theorems/2bcd4821-e4d9-57dd-965f-9364232cb336
-- title:
--   Chk Loc Frame Prim: prim X of
-- statement:
--   The Chk Loc Frame Prim construction uses the prim X of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocFramePrimJoint.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocFramePrimJoint.lean#L17-L31

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_ca.hex_5f.Def_Formalism_PeriodIntegrals_LocFramePrim
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open scoped TensorProduct Classical
open ChkLocFramePrim

theorem ChkLocFramePrim.primX_of (hS : PI.LocFramePrim.Statement) {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (w : D.what₂.Word)
    (Lb : Submodule (𝓞 X.B.I.E) (Fin X.B.I.n → X.B.I.E))
    (hFG : X.B.I.L.FG)
    (hsplit : X.B.I.L =
      PI.LocFramePrim.latSpan (fun a : Fin D.R.rS => PI.LocFramePrim.ddE X.B.I.F ^ (-((D.R.rS : ℤ) - (a : ℕ))))
          (frameOf X w).e ⊔ Lb ⊔
        PI.LocFramePrim.latSpan (fun a : Fin D.R.rS => (PI.LocFramePrim.ddE X.B.I.F ^ (-((D.R.rS : ℤ) - (a : ℕ))))⁻¹)
          (frameOf X w).f)
    (hind : LinearIndependent X.B.I.E (Fin.append (frameOf X w).e (frameOf X w).f))
    (hdir : ∀ y ∈ Lb, y ∈ Submodule.span X.B.I.E (Set.range (frameOf X w).e ∪ Set.range (frameOf X w).f) → y = 0)
    (hz : (frameOf X w).z ∈ Lb)
    (hzp : ∀ c : X.B.I.E, c • (frameOf X w).z ∈ Lb → ∃ o : 𝓞 X.B.I.E, (o : X.B.I.E) = c) :
    PrimX X w := by sorry
