-- Prove2me | solution 1 for GlobalTheory.Pst.QuotLine.charpoly_dvd_one_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:17:21.156054+00:00
-- url     : https://prove2.me/submissions/7425220a-6bd6-4469-b9c5-b51706eeff5e

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlargeStatement
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficieStatement
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentationStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimensionStatement
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Theorems.hex_36.hex_d2.Thm_GlobalTheory_Pst_QuotLine_charpoly_dvd_of_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne
open TensorProduct Module
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.QuotLine
namespace GlobalTheory.Pst.QuotLine
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E]
    [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 E)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l} {a : ℕ}
    (hb : ∀ (W : Type) [AddCommGroup W] [Module ↥LL.1 W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] ↥LL.1 W]
      [FiniteDimensional ℚ_[l] W] (ρW : Representation ↥LL.1 ↥(GK Bw.Kw) W),
      Module.rank ↥(MaximalUnramifiedExtension l) (DpstUr P ρW) ≤ finrank ℚ_[l] W)
    (r : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL.1) (c : ↥(Dec (F := E) A) →* GL (Fin 1) ↥LL.1)
    (hr : IsPst P (Bw.repE LL r)) (hc : IsPst P (Bw.repE LL c)) (v : Fin a → ↥LL.1) (hv : v ≠ 0)
    (hrel : ∀ g, Matrix.vecMul v (r g : Matrix (Fin a) (Fin a) ↥LL.1) = (c g : Matrix (Fin 1) (Fin 1) ↥LL.1) 0 0 • v)
    (σ : ↥(Weil h)) :
    haveI := hr.finite; haveI := hc.finite
    (wdRho P ι Bw h hj (Bw.repE LL c) σ).charpoly ∣ (wdRho P ι Bw h hj (Bw.repE LL r) σ).charpoly := by
  have hf : ∀ g x, (Matrix.of fun (_ : Fin 1) i => v i).mulVecLin (Bw.repE LL r g x) =
      Bw.repE LL c g ((Matrix.of fun (_ : Fin 1) i => v i).mulVecLin x) := by
    intro g x
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    change dotProduct v (Matrix.mulVec (r (Bw.e.symm g) : Matrix (Fin a) (Fin a) ↥LL.1) x) =
      ∑ j : Fin 1, (c (Bw.e.symm g) : Matrix (Fin 1) (Fin 1) ↥LL.1) 0 j * dotProduct v x
    rw [Matrix.dotProduct_mulVec, hrel, smul_dotProduct, Fin.sum_univ_one, smul_eq_mul]
  have hf0 : (Matrix.of fun (_ : Fin 1) i => v i).mulVecLin ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro h0
    have := congrFun (LinearMap.congr_fun h0 (Pi.single i 1)) 0
    change dotProduct v (Pi.single i 1) = 0 at this
    rw [dotProduct_single, mul_one] at this
    exact hi this
  exact charpoly_dvd_of_map P ι Bw h hj hb hf hf0 hr hc (Module.finrank_fin_fun _) σ
end GlobalTheory.Pst.QuotLine
