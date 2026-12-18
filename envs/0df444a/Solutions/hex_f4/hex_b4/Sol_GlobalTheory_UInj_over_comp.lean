-- Prove2me | solution 1 for GlobalTheory.UInj.over_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:58:03.380036+00:00
-- url     : https://prove2.me/submissions/01f4e80f-f438-4696-8a7d-898d457b6dde

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_7c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoTraitUniformisationsMatchingData
import Definitions.hex_2a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbacksMatchTorsionPairs
import Definitions.hex_eb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbackDvrTorsionPoints
import Definitions.hex_d2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHomExtensionOfIsOpenImmersion
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_d0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionRigidOverModuliFieldPointStatement
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnTorusComp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon GlobalTheory.PolDeg GlobalTheory.TInj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.UInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.UInj
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {J : Ideal R} {Da Db Dc : DegData R J}
    {Aa Ab Ac : PolAV (Sp (FractionRing R))} {Ga Gb Gc : Over (Sp R)}
    [GrpObj Ga] [IsCommMonObj Ga] [GrpObj Gb] [IsCommMonObj Gb] [GrpObj Gc] [IsCommMonObj Gc]
    {Ua : UnifPre J Da Aa Ga} {Ub : UnifPre J Db Ab Gb} {Uc : UnifPre J Dc Ac Gc} {f : Ga ⟶ Gb} {g : Gb ⟶ Gc} {c c'}
    (hf : Over₀ Ua Ub f c) (hg : Over₀ Ub Uc g c') : Over₀ Ua Uc (f ≫ g) (c ≫ c') := by
  intro e
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg e, ← Category.assoc, hf e, Category.assoc]
end GlobalTheory.UInj
