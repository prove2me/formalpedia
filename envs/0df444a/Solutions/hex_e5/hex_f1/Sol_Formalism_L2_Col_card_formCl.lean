-- Prove2me | solution 1 for Formalism.L2.Col.card_formCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:33:20.006249+00:00
-- url     : https://prove2.me/submissions/376c40b8-3a6a-4b8f-9c4d-8345d0e27132

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_2d.hex_c6.Thm_Formalism_L2_Col_card_orbits_fibred
import Theorems.hex_da.hex_a6.Thm_Formalism_L2_Col_finite_UniCl
import Theorems.hex_ab.hex_cf.Thm_Formalism_L2_Col_finite_autU
import Theorems.hex_27.hex_1a.Thm_Formalism_L2_Col_fibreCard
import Theorems.hex_84.hex_1f.Thm_Formalism_L2_Col_DecoSet_finite_lat_fibre
import Theorems.hex_51.hex_02.Thm_Formalism_L2_Col_decoCard_div
import Theorems.hex_05.hex_42.Thm_Formalism_L2_Col_posStar_of_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hfree : (formGSD C Λ).Free) :
    (Nat.card (formGSD C Λ).Cl : ℝ) =
      massC X.E n * (Λ.idx : ℝ) * ∏ P : ST, ((Nat.card (𝓞 X.E ⧸ P.1.asIdeal) : ℝ) ^ n - 1) := by
  have hE : PosStar X.E := posStar_of_conj hX.conjE
  have := finite_UniCl (n := n) hE
  have hfinG : Finite (GLG X.E n SG) := inferInstance
  have hfinH : Finite ↥Λ.grp := inferInstance
  let _ : MulAction (UF X.E n × ↥Λ.grp) (DecoSet X.E n ST SG) := MulAction.compHom _ (FormG.incl Λ)
  have h := card_orbits_fibred (A := UF X.E n) (H := ↥Λ.grp) (D := DecoSet X.E n ST SG) (D₀ := UniLat X.E n)
    DecoSet.lat (fun _ _ => rfl) (finite_autU hE) (fun g d hg => hfree d g hg) (decoCard X.E n ST SG)
    DecoSet.finite_lat_fibre fibreCard Quotient.out (fun c => Quotient.out_eq' c)
  rw [mul_assoc, ← decoCard_div Λ]
  exact h
end Formalism.L2.Col
