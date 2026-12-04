-- Prove2me | solution 1 for GlobalTheory.FunObj.HatFrame.approx_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:30.670671+00:00
-- url     : https://prove2.me/submissions/fec5610c-a292-455d-a0f0-69af9f3ca6a0

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_06.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticeHomApproxIntegralMatrixMod
import Theorems.hex_a2.hex_04.Thm_GlobalTheory_FunObj_HatFrame_approx_of_mem_genGrp
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_f1.hex_5e.Thm_GlobalTheory_FunObj_HatFrame_frGrp_le_genGrp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.DIV GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => Formalism.L2.Herm.intAf F E
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.FunObj.HatFrame
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin n → E)} {Λ' : Submodule (𝓞 E) (Fin m → E)}
    {β : GL (Fin n) 𝒜} {β' : GL (Fin m) 𝒜} (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ')
    {H : Submodule (𝓞 E) (Matrix (Fin m) (Fin n) E)} (hH : ∀ x ∈ H, ∀ y ∈ Λ, x *ᵥ y ∈ Λ')
    (hH' : ∀ x, (∀ y ∈ Λ, x *ᵥ y ∈ Λ') → x ∈ H) (I : Ideal (𝓞 E)) (hI : I ≠ ⊥)
    (N : Matrix (Fin m) (Fin n) 𝒮) :
    ∃ x₀ ∈ H, ∀ i j, ∃ s ∈ idS F I,
      (s : 𝒜) = HMul.hMul (HMul.hMul (β'⁻¹).val (x₀.map ι)) β.val i j - (N i j : 𝒜) := by
  set Nc : Matrix (Fin m) (Fin n) 𝒜 := Matrix.of fun i j => (N i j : 𝒜) with hNc
  set z : Matrix (Fin m) (Fin n) 𝒜 := HMul.hMul (HMul.hMul β'.val Nc) (β⁻¹).val with hz
  have hfr : HMul.hMul (HMul.hMul (β'⁻¹).val z) β.val = Nc := by
    rw [hz, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  have hz1 : z ∈ frGrp β β' (idS F ⊤) := by
    intro i j
    refine ⟨N i j, by rw [idS, Ideal.map_top]; trivial, ?_⟩
    rw [hfr]
    rfl
  have hz2 := frGrp_le_genGrp hβ hβ' hH' ⊤ hz1
  rw [Submodule.top_smul] at hz2
  obtain ⟨x₀, hx₀, hd⟩ := approx_of_mem_genGrp hβ hβ' hH I hI z hz2
  refine ⟨x₀, hx₀, fun i j => ?_⟩
  obtain ⟨s, hs, e⟩ := hd i j
  refine ⟨s, hs, ?_⟩
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hfr]
  rfl
end GlobalTheory.FunObj.HatFrame
