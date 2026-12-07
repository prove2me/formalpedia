-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.sum_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:56:26.952228+00:00
-- url     : https://prove2.me/submissions/2f3563e1-dc78-45b5-8529-fa37e19ab71d

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_Mem_Col2_KerRat_sum_cl
import Theorems.hex_0b.hex_47.Thm_GlobalTheory_Mem_Col2_KerRat_csOf_eq
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_bb.hex_3d.Thm_GlobalTheory_Mem_Col2_KerRat_sum_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution {E K M β : Type} [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] [AddCommGroup M] [Module K M]
    {n : ℕ} (S : GStep E K n) {i : Fintype S.Cl} [Fintype β] (e : β ≃ S.β) (T : β → GSD K) (hT : ∀ a, (T a).Ok)
    (π : ∀ a, S.D (e a) → (T a).D) (hs : ∀ a, Function.Surjective (π a))
    (h1 : ∀ a (g : S.G (e a)) d, ∃ g' : (T a).G, π a (g • d) = g' • π a d)
    (h2 : ∀ a (g' : (T a).G) d d', g' • π a d = π a d' → ∃ g : S.G (e a), g • d = d')
    (h3 : ∀ a d, Nat.card (MulAction.stabilizer (S.G (e a)) d) = Nat.card (MulAction.stabilizer (T a).G (π a d)))
    (F : S.Cl → M) (f : ∀ a, (T a).D → M) (hF : ∀ a q, F ⟨e a, q⟩ = f a (π a (S.rp _ q)))
    (hf : ∀ a (g : (T a).G) d, f a (g • d) = f a d) :
    ∑ c, ((Nat.card (S.Stab c) : ℕ) : K)⁻¹ • F c = ∑ a, (T a).csOf (hT a) (T a).outSec (f a) := by
  letI : ∀ b, Fintype (MulAction.orbitRel.Quotient (S.G b) (S.D b)) :=
    fun b => @Fintype.ofFinite _ (Finite.of_injective (@Sigma.mk _ (fun b => MulAction.orbitRel.Quotient (S.G b) (S.D b)) b)
      sigma_mk_injective)
  rw [sum_cl]
  refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
  rw [csOf_eq]
  letI := (hT a).fintypeCl
  refine (sum_cover (π a) (hs a) (h1 a) (h2 a) (h3 a) (S.rp _) (S.rp_spec _) _ (T a).outSec.spec (f a) (hf a)).symm.trans ?_
  exact Finset.sum_congr rfl fun q _ => congrArg _ (hF a q).symm
end GlobalTheory.Mem.Col2.KerRat
