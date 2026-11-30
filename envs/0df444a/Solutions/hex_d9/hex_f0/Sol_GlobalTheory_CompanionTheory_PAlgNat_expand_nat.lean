-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PAlgNat.expand_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:12.637508+00:00
-- url     : https://prove2.me/submissions/d917bb89-63cc-4aeb-a667-e1ad63eb3950

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorialityOfPeriodRingMaps
import Theorems.hex_b4.hex_04.Thm_GlobalTheory_CompanionTheory_PAlgNat_mapAcris_acrisOfTilt
import Theorems.hex_e6.hex_3f.Thm_GlobalTheory_CompanionTheory_PAlgNat_mapAcr_expand
import Theorems.hex_88.hex_2f.Thm_GlobalTheory_CompanionTheory_PAlgNat_mapU_sharp
import Theorems.hex_80.hex_59.Thm_GlobalTheory_CompanionTheory_PAlgNat_mapUnits_unitsOfTilt
import Theorems.hex_23.hex_84.Thm_GlobalTheory_CompanionTheory_PAlgNat_mk_mapAcr_toAcr
import Theorems.hex_36.hex_59.Thm_GlobalTheory_CompanionTheory_PAlgNat_algebraMap_eq_acrisOfTilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PAlgNat
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.PAlgNat
theorem _root_.solution {l : ℕ} [Fact l.Prime] (A : PAlg l) (B : PAlg l) (f : A ⟶ B) :
    (∀ a, mapAcr f 1 (A.aTo1 a) = B.aTo1 (Hom.f f a)) ∧
    (∀ c : ℕ →₀ A.A, mapAcr f 1 (A.expand c) = B.expand (c.mapRange (Hom.f f) (map_zero _))) ∧
    (∀ a, mapU f (A.sharp a) = B.sharp (Hom.f f a)) ∧
    (∀ a, mapUn f 1 (A.aToU1 a) = B.aToU1 (Hom.f f a)) ∧
    (∀ n x, Ideal.Quotient.mk (B.Fil n 1) (mapAcr f n (A.toAcr n x)) = B.uToQ n (mapU f (A.th x))) ∧
    ∀ x : Ainf l, algebraMap (Ainf l) (A.Acr 1) x = A.aTo1 (A.s (x.coeff 0)) :=
  ⟨mapAcris_acrisOfTilt f, mapAcr_expand f, mapU_sharp f, mapUnits_unitsOfTilt f, mk_mapAcr_toAcr f, algebraMap_eq_acrisOfTilt A⟩
end GlobalTheory.CompanionTheory.PAlgNat
