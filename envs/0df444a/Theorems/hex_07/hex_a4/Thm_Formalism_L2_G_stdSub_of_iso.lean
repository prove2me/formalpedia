-- Prove2me | Theorems.hex_07.hex_a4.Thm_Formalism_L2_G_stdSub_of_iso
-- name    : Formalism.L2.G.stdSub_of_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:54.738464+00:00
-- url     : https://prove2.me/theorems/07a45abd-6cb8-5f63-b762-28139d28c92d
-- title:
--   G: std Sub of iso
-- statement:
--   The G construction uses the std Sub of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/StdSub.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/StdSub.lean#L34-L50

import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Definitions.hex_8d.hex_e2.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
variable {p n' : ℕ} [hp : Fact p.Prime] {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.L2.G.stdSub_of_iso (hD : HidaSetting p n' W Qq O Kf ι σ j w) (eW : WQ p n' ≃+* W) (eQ : QQ p n' ≃+* Qq)
    (heq : ∀ x, eQ (algebraMap (WQ p n') (QQ p n') x) = algebraMap W Qq (eW x))
    (X : ExtOf (OO p n') (KO p n') O Kf)
    (hι : ∀ y, ι (eQ y) = X.φK (iota p n' y)) (hj : ∀ x, j (eW x) = X.φ (jO p n' x)) (hw : X.φ (wU p n') = w) :
    ∃ (Os Ks : Type) (_ : CommRing Os) (_ : IsDomain Os) (_ : IsDiscreteValuationRing Os) (_ : Field Ks)
      (_ : Algebra Os Ks) (ιs : Qq →+* Ks) (js : W →+* Os) (ws : Os) (φ : Os →+* O) (φK : Ks →+* Kf),
      (∀ x : Os, φK (algebraMap Os Ks x) = algebraMap O Kf (φ x)) ∧ φ.Finite ∧
      UnramifiedQuadraticSetting p n' W Qq Os Ks ιs σ js ws ∧ φK.comp ιs = ι ∧ φ.comp js = j ∧ φ ws = w := by sorry
