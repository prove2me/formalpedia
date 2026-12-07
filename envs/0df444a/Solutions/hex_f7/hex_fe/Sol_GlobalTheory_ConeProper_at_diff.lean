-- Prove2me | solution 1 for GlobalTheory.ConeProper.at_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:54:21.305931+00:00
-- url     : https://prove2.me/submissions/527ee5b7-1a58-4dec-85f1-a83b564ae421

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentitySecond
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeProper
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ConeCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}
namespace GlobalTheory.ConeProper
theorem _root_.solution {k : UA σ X.J} (hk : k ∈ UAtSub σ X (evI F)) {l : (AE F E)ˣ} (hl : l ∈ idelesAt E (evI F))
    (x : Fin n → AE F E) (i : Fin n) : At (evI F) ((mat k⁻¹ *ᵥ ((l : AE F E) • x) - x) i) := by
  intro u hu
  have h1 : u • (mat k⁻¹ - 1) = 0 := (UAtSub σ X (evI F)).inv_mem hk u hu
  have h2 : u • ((l : AE F E) - 1) = 0 := hl u hu
  have e : mat k⁻¹ *ᵥ ((l : AE F E) • x) - x = (mat k⁻¹ - 1) *ᵥ ((l : AE F E) • x) + ((l : AE F E) - 1) • x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_smul, one_smul]; abel
  have h3 : u • (mat k⁻¹ *ᵥ ((l : AE F E) • x) - x) = 0 := by
    rw [e, smul_add, ← Matrix.smul_mulVec, h1, ← smul_assoc, h2, Matrix.zero_mulVec, zero_smul, add_zero]
  exact congrFun h3 i
end GlobalTheory.ConeProper
