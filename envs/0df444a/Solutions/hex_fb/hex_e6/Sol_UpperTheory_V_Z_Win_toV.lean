-- Prove2me | solution 1 for UpperTheory.V.Z.Win.toV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:56:28.897694+00:00
-- url     : https://prove2.me/submissions/8cc40cca-64e8-45bf-aae0-412a3d8195c0

import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_2a.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AbsCentral
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_0e.hex_69.Thm_GlobalTheory_LocLanglands_Laws_nu_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.V.Z.Win
theorem _root_.solution {rc : IrrGL (w.adicCompletion E) → WD h} (H : IsRec h rc) : IsRecV h rc :=
  let ⟨a, ha, ε, _, k⟩ := H
  ⟨a, ha, ε, k.dim, k.one, k.langlands, k.det, k.prod, k.supp, k.sph, k.sat, k.cusp, k.nu_eq,
    fun x ω hω σ => by rw [k.central x ω hω σ], fun x χ hχ _ => k.twist x χ hχ, fun x ω _ => k.central x ω,
    fun n π π' _ => k.dual n π π', fun _ _ _ e => k.bij.1 e⟩
end UpperTheory.V.Z.Win
