-- Prove2me | solution 1 for GlobalTheory.PlaceModel.mem_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:34:46.146517+00:00
-- url     : https://prove2.me/submissions/980a3a7f-f971-4228-a072-091d726302a1

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_4d.hex_60.Thm_GlobalTheory_PlaceModel_infPart_half
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_db.hex_70.Thm_GlobalTheory_DualPairCheck_gram_star
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_WeilUnramifiedCompare_hT_coord
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_WeilUnramifiedCompare_intAf_mul
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_WeilUnramifiedCompare_mem_hermitianStandardLattice_iff_pairing_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceModel
open GlobalTheory.DualPairCheck (cA_incA gram_star trace_cA star_purely_imaginary_eq_neg)
open GlobalTheory.WeilUnramifiedCompare (mem_hermitianStandardLattice_iff_pairing_integral hT_coord intAf_mul)
variable {D : D7} (S T : HSp D)
variable {S T} {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
  {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
namespace GlobalTheory.PlaceModel
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hε : IsPlaceIdem D v ε)
    (hdual : ∀ u : WO S T, u.map (infPart D) = 0 → (u ∈ (latO S T LS LT fun _ => True) ↔
      ∀ u' ∈ (latO S T LS LT fun _ => True), ψ (symplO S T u u') = 1))
    {a : AE D} (ha : a * a = a) (h1 : algebraMap (AF D.host.F) (AE D) ε * a = a)
    (h2 : algebraMap (AF D.host.F) (AE D) ε * cA D a = cA D a) (x : WO S T) (hx : x ∈ half S T a)
    (h : ∀ y ∈ (latO S T LS LT fun w => w = v) ⊓ half S T (cA D a), ψ (symplO S T x y) = 1) :
    x ∈ (latO S T LS LT fun w => w = v) ⊓ half S T a := by
  have := idem_smul_mem hε ha h1 ((hdual x (infPart_half hε h1 hx)).2 fun u hu => by
    have := h _ (idem_smul_mem hε (by rw [← map_mul, ha]) h2 hu)
    rwa [← symplO_smul, (mem_half S T).1 hx] at this)
  rwa [(mem_half S T).1 hx] at this
end GlobalTheory.PlaceModel
