-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.eps_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:26.574138+00:00
-- url     : https://prove2.me/submissions/12399389-9ba5-4350-8da9-e00e16666c7b

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Genus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "𝓛" => latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮
namespace GlobalTheory.Mass.Genus
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {g h : GL (Fin n) 𝒜}
    (e : bc (prV (E := E) v) g = bc (prV (E := E) v) h) (u : Fin n → 𝒜) :
    afsplitEps E v • ((g⁻¹).1 *ᵥ u) = afsplitEps E v • ((h⁻¹).1 *ᵥ u) := by
  have e' : bc (prV (E := E) v) g⁻¹ = bc (prV (E := E) v) h⁻¹ := by rw [map_inv, map_inv, e]
  rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec]
  congr 1
  ext i j
  have e'' := Units.ext_iff.1 e'
  have := congrArg (afsplitIE v) (congrFun (congrFun e'' i) j)
  rw [afsplit_coe_bc_prV, afsplit_coe_bc_prV, Matrix.map_apply, Matrix.map_apply, afsplit_decomp,
    afsplit_decomp] at this
  exact this
end GlobalTheory.Mass.Genus
