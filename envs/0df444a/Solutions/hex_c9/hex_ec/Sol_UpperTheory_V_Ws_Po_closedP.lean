-- Prove2me | solution 1 for UpperTheory.V.Ws.Po.closedP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:49.601915+00:00
-- url     : https://prove2.me/submissions/09385eac-eb74-4d64-a687-da25c42cf335

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompSelf
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_f9.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartL
import Definitions.hex_e3.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartP
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CompKer
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PhiCond
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_c6.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ClosedOfSet
import Theorems.hex_4b.hex_3b.Thm_UpperTheory_V_Ws_Po_one_iff
import Theorems.hex_33.hex_15.Thm_UpperTheory_V_Ws_Po_closed_of_set
import Theorems.hex_3b.hex_59.Thm_UpperTheory_V_Ws_Po_union_iff
import Theorems.hex_3b.hex_ec.Thm_UpperTheory_V_Ws_Po_mult_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Po
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [hl : Fact l.Prime] {c : Coef l} (D : Raw Ω c)
namespace UpperTheory.V.Ws.Po
theorem _root_.solution (p : ℕ) : (D.condP p).IsClosed := closed_of_set _ fun R _ _ _ r => by
  refine ⟨{x | ∃ (g : D.Gp _) (i j : Fin 4),
      x = (adj (r.hom g) * r.hom g - algebraMap c.O R (D.th g) • (1 : GradeZeroInterpolatingElement.M4 R)) i j} ∪
    {x | ∃ (g : D.Gp p) (i j : Fin 4), (g : G ℚ Ω) ∈ D.Ip p ⊓ D.ψ.ker ∧ x = (r.hom g - 1) i j},
    fun R' _ _ _ f => Iff.trans (and_congr (mult_iff D r f) ?_) union_iff⟩
  refine ⟨?_, fun h g hg => (one_iff (f : R →+* R') (r.hom g)).2 fun i j => h _ ⟨g, i, j, hg, rfl⟩⟩
  rintro h _ ⟨g, i, j, hg, rfl⟩
  exact (one_iff (f : R →+* R') (r.hom g)).1 (h g hg) i j
end UpperTheory.V.Ws.Po
