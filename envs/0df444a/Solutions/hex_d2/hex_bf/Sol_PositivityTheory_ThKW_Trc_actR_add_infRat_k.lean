-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.actR_add_infRat_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:55:01.903204+00:00
-- url     : https://prove2.me/submissions/22528620-f6f2-43c9-9111-624b2226571a

import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_97.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutDef
import Definitions.hex_2f.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_GamQFEqOneIffK
import Definitions.hex_c2.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutLat
import Definitions.hex_c8.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_IsStdCharFOfIsGoodK
import Definitions.hex_18.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_HermitianFormSelfadjointGlobal
import Definitions.hex_2e.hex_72.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutSer
import Definitions.hex_dd.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutTraceA
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_31.Thm_GlobalTheory_RatTrace_act_ratW
import Theorems.hex_b5.hex_68.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_actOF_k
import Theorems.hex_ed.hex_fe.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_ratWF_k
import Theorems.hex_7c.hex_ac.Thm_PositivityTheory_ThKW_Trc_act_ratW
import Theorems.hex_42.hex_e4.Thm_PositivityTheory_ThKW_piWF_actOF_k
import Theorems.hex_f2.hex_64.Thm_PositivityTheory_ThKW_piWF_ratWF_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Trc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (C : _root_.PositivityTheory.ThKW.Ctx_k σ B JS JT ξ₀ θ ι) (ha : IsRatF σ JS g a) (hb : IsRatF σ JT h⁻¹ b)
    (y : Matrix (Fin nT) (Fin nS) E) (v : IxF F nS nT → ℂ) :
    mMF σ JS JT θ (g⁻¹, h⁻¹) *ᵥ (infRatF (tauB B) y + v) =
      infRatF (tauB B) (b * y * a) + mMF σ JS JT θ (g⁻¹, h⁻¹) *ᵥ v := by
  rw [mulVec_add, ← _root_.PositivityTheory.ThKW.piWF_ratWF_k C y, ← _root_.PositivityTheory.ThKW.piWF_ratWF_k C (b * y * a), ← act_ratW ha hb, _root_.PositivityTheory.ThKW.piWF_actOF_k C]
end PositivityTheory.ThKW.Trc
