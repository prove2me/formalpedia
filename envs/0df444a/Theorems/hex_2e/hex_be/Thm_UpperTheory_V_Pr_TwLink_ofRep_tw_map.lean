-- Prove2me | Theorems.hex_2e.hex_be.Thm_UpperTheory_V_Pr_TwLink_ofRep_tw_map
-- name    : UpperTheory.V.Pr.TwLink.ofRep_tw_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:58:03.320531+00:00
-- url     : https://prove2.me/theorems/2ebe8987-167f-5095-b51d-436da2d32dbd
-- title:
--   Tw Link: of Rep tw map
-- statement:
--   The Tw Link construction uses the of Rep tw map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PhiMaps.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PhiMaps.lean#L26-L28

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

theorem UpperTheory.V.Pr.TwLink.ofRep_tw_map (f : A →ₐ[O] A') (ρ : NRep F n A) :
    (GDet.ofRep (K.tw ρ)).map (f : A →+* A') = GDet.ofRep (K.tw (ρ.map (f : A →+* A'))) := by sorry
