-- Prove2me | Theorems.hex_21.hex_65.Thm_UpperTheory_V_Pr_TwLink_IsPhi_maps
-- name    : UpperTheory.V.Pr.TwLink.IsPhi.maps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:28.484737+00:00
-- url     : https://prove2.me/theorems/2165f044-8558-5254-8e8d-28b93907eeb1
-- title:
--   Is Phi: maps
-- statement:
--   The Is Phi construction uses the maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PhiMaps.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PhiMaps.lean#L59-L68

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
  {F : Frame l (ResidueField O)} {n : ℕ} {G : W.GFrame l} {r : W.Resid G O n} (K : TwLink F r)
  {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']

theorem UpperTheory.V.Pr.TwLink.IsPhi.maps {B : W.UniversalOrdinaryDeterminantRing r} {S : Space O F n} {Φ : B.B →ₐ[O] S.B} (h : K.IsPhi B S Φ)
    (f : S.A →ₐ[O] A') :
    B.u.Maps ((f.comp (S.inc.comp Φ) : B.B →ₐ[O] A') : B.B →+* A') (GDet.ofRep (K.tw (S.u.map (f : S.A →+* A'))))
      (K.twψ (S.u.map (f : S.A →+* A'))) := by sorry
