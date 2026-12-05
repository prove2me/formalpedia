-- Prove2me | solution 1 for GlobalTheory.Mem.VolMass.volumes_eq_masses_of_unfold
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:54.344664+00:00
-- url     : https://prove2.me/submissions/82be482d-04bc-4284-86f1-cc6709846429

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetsMassLevel
import Definitions.hex_5c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdAll
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesEqMassesOfUnfold
import Theorems.hex_c2.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_mass_volume_identity_of_class_decomp
import Theorems.hex_2a.hex_b2.Thm_Formalism_L2_Theta_VolTieG_volTie
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_unfolding
import Theorems.hex_11.hex_a5.Thm_Formalism_MainNotions_StandardLattice_volume_eq_mass_of_definite
import Theorems.hex_54.hex_c2.Thm_GlobalTheory_DefiniteDecompObj_doubleCosets_mass
import Theorems.hex_96.hex_04.Thm_GlobalTheory_genusMassStd_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.VolMass
theorem solution :
    (∀ D : D7, StandardLattice.VolTie D → StandardLattice.VolumeRatio₂ D) → ∀ D : D7, Formalism.L2.Theta.VolTieG D → StandardLattice.VolumeEqMass₂ D := by
  exact fun hU D hV =>
    have hT : StandardLattice.VolTie D := Formalism.L2.Theta.VolTieG.volTie hV
    StandardLattice.volume_eq_mass_of_definite D (StandardLattice.volumeMass_of_unfolding D (hU D hT))
      (Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.mass_volume_identity_of_class_decomp D hT (GlobalTheory.genusMassStd_all D)
        (GlobalTheory.DefiniteDecompObj.doubleCosets_mass D))
