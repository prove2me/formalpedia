-- Prove2me | solution 1 for Besicovitch.endpointCertificateMap_contracting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:57.546415+00:00
-- url     : https://prove2.me/submissions/b40407fe-f4d4-47c7-b2d7-04a5b1b21d7c

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_32.hex_51.Thm_Besicovitch_endpointCertificateMap_lipschitzOn

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    ContractingWith (1 / 10 ^ 9 : ℝ≥0)
      (endpointCertificateMap_mapsTo.restrict endpointCertificateMap
        endpointCertificateBox endpointCertificateBox) := by
  exact ⟨by norm_num, endpointCertificateMap_lipschitzOn.mapsToRestrict
    endpointCertificateMap_mapsTo⟩
end Besicovitch
