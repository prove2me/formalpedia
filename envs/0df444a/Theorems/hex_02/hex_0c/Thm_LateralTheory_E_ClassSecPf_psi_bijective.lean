-- Prove2me | Theorems.hex_02.hex_0c.Thm_LateralTheory_E_ClassSecPf_psi_bijective
-- name    : LateralTheory.E.ClassSecPf.psi_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:56:21.557339+00:00
-- url     : https://prove2.me/theorems/020c398f-1f05-5faa-9376-463e7c268a6b
-- title:
--   Class Sec Pf: psi bijective
-- statement:
--   The Class Sec Pf construction uses the psi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClassSecPf.lean#L99-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClassSecPf.lean#L99-L119

import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
import Definitions.hex_06.hex_ba.Def_Development_EtaleCohomology_EtaleSheaves_ClassSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.ClassSecPf
variable {R : Type} [CommRing R] (X : Scheme.{0}) (F : Shv R) (n : ℤ)
variable (e : ∀ G : Shv R, ((free R).obj (yoneda.obj X) ⟶ G) ≃+ Sec G X)
  (he : ∀ {G G' : Shv R} (φ : G ⟶ G') (f : (free R).obj (yoneda.obj X) ⟶ G), e G' (f ≫ φ) = Sec.map φ (e G f))

theorem LateralTheory.E.ClassSecPf.psi_bijective : Function.Bijective (psi X F n e he) := by sorry
