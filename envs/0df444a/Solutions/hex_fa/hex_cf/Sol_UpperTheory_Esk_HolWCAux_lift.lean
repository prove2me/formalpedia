-- Prove2me | solution 1 for UpperTheory.Esk.HolWCAux.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:29:24.25672+00:00
-- url     : https://prove2.me/submissions/c0d2010f-2ac1-45ff-b935-4416dfb65fda

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_57.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkComm
import Definitions.hex_29.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkReps
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_df.hex_56.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfHolWC
import Theorems.hex_43.hex_f7.Thm_UpperTheory_Esk_HolWCAux_eig_iff
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_28.hex_bb.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_eig_iff
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ConstBasis_eig_iff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_EigFlat_eig_iff
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_25.hex_ba.Thm_GlobalTheory_FrameLift_eig_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_77.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eig_iff
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HolWCAux
open UpperTheory.Esk
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.Esk.HolWCAux
theorem _root_.solution [IsTotallyReal F] (hH0 : H0) (hRel : HRel) (hH2a : H2a) (hH2d : H2d) (hH2e : H2e)
    {k : InfinitePlace F → ℕ} {c : Pl F → ℕ} (hc : {w | c w ≠ 0}.Finite) {ω : HChar F} (hω : IsOfFinOrder ω)
    {χ : Hc c →* ℂˣ} (hχ : IsChi c ω χ) (hS : Sgn k ω) (h1 : ∀ v, 1 ≤ k v)
    {f : X (InfinitePlace F) × GF F → ℂ} (hf : (mkDat c χ).IsForm k f) (hf0 : f ≠ 0)
    (na : Pl F → ℕ) (aw : ∀ w, Fin (na w) → GF F) (haw : ∀ w, IsReps c [w] (aw w)) (α s : Pl F → ℂ)
    (heig : ∀ w, α w • Dat.Op (aw w) f = s w • f) :
    ∃ φ' : TR.Sm F 2, IsHolV k c ω φ' ∧ φ' ≠ 0 ∧ TR.IsCuspForm φ' ∧
      ∀ w, α w • Uop w (locSm F w) (c w) φ' = s w • φ' := by
  obtain ⟨ψ, hψ⟩ := (hRel F k).1 f
  obtain ⟨hψS, hhol⟩ := hH2d F k c hc ω χ hω hχ hS h1 f ψ hf hψ
  have hne : (⟨ψ, hψS⟩ : TR.Sm F 2) ≠ 0 := by
    intro h
    apply hf0
    have h' : ψ = 0 := congrArg Subtype.val h
    rw [h'] at hψ
    exact (hRel F k).2.2.1 _ _ _ hψ (hRel F k).2.2.2.2.1
  refine ⟨⟨ψ, hψS⟩, hhol, hne, ?_, ?_⟩
  · exact hH2e F k c ω _ hω h1 hhol (hH2a F k c hc ω χ hω hχ hS h1 f ψ hf hψ).2.2.2
  · intro w
    have hfix := (hH0 F k c ω _ hhol hne).2.1
    exact (eig_iff hRel (haw w) hψ hfix (α w) (s w)).1 (heig w)
end UpperTheory.Esk.HolWCAux
