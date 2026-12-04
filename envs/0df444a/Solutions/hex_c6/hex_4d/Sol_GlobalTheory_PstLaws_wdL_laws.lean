-- Prove2me | solution 1 for GlobalTheory.PstLaws.wdL_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:27.106941+00:00
-- url     : https://prove2.me/submissions/0067868d-a6e1-4511-ae79-88c6c7012b5c

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Theorems.hex_eb.hex_83.Thm_GlobalTheory_PstLaws_lpDim_wdAt
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_PstLaws_unr_wdAt_iff
import Theorems.hex_8e.hex_2f.Thm_GlobalTheory_PstLaws_wdParameterAt_monodromy_zero_iff_potCrystalline
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_Pst_isCrysW_iff
import Theorems.hex_ec.hex_43.Thm_GlobalTheory_Pst_isPotCrysW_iff
import Theorems.hex_f5.hex_e3.Thm_GlobalTheory_Pst_isdRW_iff
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_Published_DeRhamPotSemistable_isPstAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstLaws
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PstLaws
theorem _root_.solution (hB : GlobalTheory.Published.DeRhamPotSemistable) (l : ℕ) [Fact l.Prime] (P : LocPrime l)
    (AI : LocAinf l P) (T : LocTied l P AI) (ι : Qbar l ≃+* ℂ)
    (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
    (br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O)
    (hpl : ∀ w, IsPlaceOver (pl w) w) (hbr : ∀ w hw, Induces (br w hw))
    {a : ℕ} (r : G E Ω →* GL (Fin a) (Qbar l)) (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ placesOver E l) :
    (wdL P ι pl br r hpl hbr w hw).lpDim = a ∧
    (Continuous (fun g => ((r g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l))) →
      IsdRW P pl br r w →
      ((wdL P ι pl br r hpl hbr w hw).unr ↔ IsCrysW P pl br r w) ∧
      ((wdL P ι pl br r hpl hbr w hw).mono0 ↔ IsPotCrysW P pl br r w)) := by
  refine ⟨lpDim_wdAt _ _ _ P ι _, fun hc hd => ?_⟩
  have hp := hB.isPstAt T (br w hw) (resDec pl r w) (hc.comp continuous_subtype_val)
    ((isdRW_iff P pl br r hw).mp hd)
  rw [isCrysW_iff P pl br r hw, isPotCrysW_iff P pl br r hw]
  exact ⟨unr_wdAt_iff _ _ _ P ι _ hp, wdParameterAt_monodromy_zero_iff_potCrystalline _ _ _ P ι _ hp⟩
end GlobalTheory.PstLaws
