-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:30.684972+00:00
-- url     : https://prove2.me/submissions/412f081d-482f-4422-b7df-dc6c8f1ccb3f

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
    (gramCertificates 5).pUpper = 1 / 2 := rfl
end Besicovitch
