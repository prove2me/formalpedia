-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_DiscCoch_comp___60e0b41f1de5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:23.54598+00:00
-- url     : https://prove2.me/submissions/027651c9-dd3c-4888-ab93-aba51f7644eb

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_3d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPosStatement
import Definitions.hex_6b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheafStatement
import Definitions.hex_ac.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueCochainOnDiscProduct
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteProjBundleModelCohomologyEquivProdFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DiscCoch
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {F : PSh}
namespace GlobalTheory.EtC.DiscCoch
theorem _root_.solution {K L M : Cx R} {n m : ℤ} (hm : n + 1 = m) (f : K ⟶ L) (γ : Cochain L M n) :
    δ n m ((Cochain.ofHom f).comp γ (zero_add n)) = (Cochain.ofHom f).comp (δ n m γ) (zero_add m) := by
  rw [δ_zero_cochain_comp _ _ _ hm, δ_ofHom, Cochain.zero_comp, smul_zero, add_zero]
end GlobalTheory.EtC.DiscCoch
