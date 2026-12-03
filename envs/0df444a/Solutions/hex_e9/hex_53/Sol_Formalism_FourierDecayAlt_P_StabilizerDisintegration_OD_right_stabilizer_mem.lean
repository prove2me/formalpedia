-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD.right_stabilizer_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:49:12.105822+00:00
-- url     : https://prove2.me/submissions/a4d8987f-3802-4e7f-9149-dc3f7ca7f306

import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
import Definitions.hex_4c.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightStabilizerMem
import Theorems.hex_dd.hex_6a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_rhoP_N
import Theorems.hex_f1.hex_89.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_uP_UT
import Theorems.hex_5f.hex_7e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_det_UT
import Theorems.hex_df.hex_8d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_n_in_S
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_ba.hex_3a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_uMap_inv
import Theorems.hex_e9.hex_c5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_det_UT
import Theorems.hex_8b.hex_e4.Thm_Formalism_FourierDecayAlt_P_c2_tau_mem
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_a9.hex_31.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_mul
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (S : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) {w : Equiv.Perm (Fin (r + 1))}
  {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0) (hZw : Zhat k r S.z S.z' γ = C2.monoP w d)
  (hpos : 0 < Gf k r S.z S.z' γ)
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ))
  (he : ∀ p, G.upper (e p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ)
include hγ hd hZw hpos
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
theorem _root_.solution (x : C2.Lstidx w → ℂ) (u : G.UT (r + 1) → ℂ) : m0R S γ w x u ∈ C2.N0set k r S.z' := by
  have hz' : C2.StdZ k r S.z' := ⟨S.z'_mem, S.T'_pos⟩
  have hUF := Formalism.FourierDecayAlt.P.unipotent_map_frame k r S.z' hz'
  have hρ := rhoP_N S hγ hd hZw hpos x
  have hτa := A.tau_N hz' (uP_UT S hγ hd hZw hpos x u)
  have hτ := A.tau_N hz' (UC.upper_mem u)
  have h1 := WeylGroupFacts.mem_n_inv hτa
  have hN : m0R S γ w x u ∈ Nset k r := WeylGroupFacts.mem_n_mul (WeylGroupFacts.mem_n_mul h1 hρ) hτ
  refine ⟨hN, ?_⟩
  unfold m0R
  rw [(hUF.1 _ (A.n_in_S (WeylGroupFacts.mem_n_mul h1 hρ))).2.2 _ (A.n_in_S hτ),
    (hUF.1 _ (A.n_in_S h1)).2.2 _ (A.n_in_S hρ), A.uMap_inv hz' hτa,
    (Formalism.FourierDecayAlt.P.c2_tau_mem k r S.z' hz' _ (uP_UT S hγ hd hZw hpos x u)).2.2,
    (Formalism.FourierDecayAlt.P.c2_tau_mem k r S.z' hz' _ (UC.upper_mem u)).2.2, Matrix.mul_assoc,
    Matrix.adjugate_mul, A.det_UT (uP_UT S hγ hd hZw hpos x u), one_smul]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
