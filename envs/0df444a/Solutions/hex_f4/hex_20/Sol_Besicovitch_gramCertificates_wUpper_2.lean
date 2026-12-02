-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:52.484248+00:00
-- url     : https://prove2.me/submissions/2e9c862c-153b-4f90-8dab-81b6dc084804

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 2).wUpper = 7 / 10 := rfl
end Besicovitch
