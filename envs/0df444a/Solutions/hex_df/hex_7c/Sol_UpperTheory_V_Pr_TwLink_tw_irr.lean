-- Prove2me | solution 1 for UpperTheory.V.Pr.TwLink.tw_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:41.99201+00:00
-- url     : https://prove2.me/submissions/20c7eb05-2832-47d5-9941-2be1195662a3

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
namespace UpperTheory.V.Pr
namespace TwLink
theorem _root_.solution (ρ : NRep F n A) (h : MatIrr ⊤ ρ.r) : MatIrr ⊤ (K.tw ρ) := by
  intro W hW
  refine h W fun g _ v hv => ?_
  obtain ⟨g', rfl⟩ := K.π_surj g
  have h1 := W.smul_mem (((K.κA A g')⁻¹ : Aˣ) : A) (hW g' trivial v hv)
  change _ • ((((K.κA A g' : Aˣ) : A) • ρ.r (K.π g')) *ᵥ v) ∈ W at h1
  rwa [Matrix.smul_mulVec, smul_smul, Units.inv_mul, one_smul] at h1
end TwLink
end UpperTheory.V.Pr
